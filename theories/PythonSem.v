(** Python subset の big-step 意味論。

    環境は不変の連想リスト (先頭から検索)。関数 ([PyLambda]) は、作られた時点の環境を
    捕捉するクロージャ。[PyLetRec] や [PyDefs] の関数群は、呼ばれたとき、群の名前が
    束縛された環境で本体を評価する (再帰クロージャ群)。

    これは Python 本来の「関数スコープ + 参照捕捉」に対する簡易モデルで、
    次のサイドコンディションを翻訳器が満たすことで正当化される:
    (1) 変数名は、束縛の入れ子の深さで決まる。同じ名前が入れ子で再束縛されることがあるが、
        内側の本体は、外側の同名の変数を参照しない (翻訳が保証する)
    (2) 変数は使用より前に定義される ([PyLetRec] / [PyDefs] 群内の相互参照を除く)
    (3) [PyLetRec] の名前は、実際の Python では (walrus で) 束縛されるが、すぐ呼ぶ lambda
        の中に閉じ込めて印字されるので、群の外からは見えず、兄弟の式とも衝突しない *)
From Stdlib Require Import String ZArith List Bool.
From PyCert Require Import Common Python.
Import ListNotations.

Inductive pval : Type :=
| PyVTuple (vs : list pval)
| PyVInt   (n : Z)
| PyVStr   (s : string)
| PyVBool  (b : bool)
| PyVNone
| PyVRaise
  (* 補助関数 [raise_] ([PyRuntimeRaise])。文字列を受け取り、その例外を投げる。 *)
| PyVClos  (env : list (pident * pval)) (x : pident) (body : pyexpr)
  (* [lambda x: body]。env は作られた時点の環境。 *)
| PyVRec   (env : list (pident * pval)) (fs : list pydef) (i : nat).
  (* 関数群の i 番目の関数。env は作られた時点の環境。 *)

Definition penv := list (pident * pval).

Fixpoint plookup (x : pident) (env : penv) : option pval :=
  match env with
  | [] => None
  | (y, v) :: r => if pident_eqb x y then Some v else plookup x r
  end.

(** 出力の冒頭の補助関数だけが束縛された、実行開始時の環境 *)
Definition prelude_env : penv := [(PyRuntimeRaise, PyVRaise)].

(** 関数群が束縛する名前 → 再帰クロージャ *)
Definition rec_env (env : penv) (fs : list pydef) : penv :=
  map (fun jf => match snd jf with PyDef f _ _ => (f, PyVRec env fs (fst jf)) end)
      (combine (seq 0 (length fs)) fs).

(** 式の評価 *)
Inductive pyevaluate : penv -> pyexpr -> result pval -> Prop :=
| pyeval_name env x v :
    plookup x env = Some v -> pyevaluate env (PyName x) (Ok v)
| pyeval_none env : pyevaluate env PyNone (Ok PyVNone)
| pyeval_int env n : pyevaluate env (PyInt n) (Ok (PyVInt n))
| pyeval_str env s : pyevaluate env (PyStr s) (Ok (PyVStr s))
| pyeval_tuple env es r :
    pyevaluate_list env es r ->
    pyevaluate env (PyTuple es) (map_result PyVTuple r)
| pyeval_subscript_ok env e idx vs n v :
    pyevaluate env e (Ok (PyVTuple vs)) -> pyevaluate env idx (Ok (PyVInt n)) ->
    (0 <= n)%Z -> nth_error vs (Z.to_nat n) = Some v ->
    pyevaluate env (PySubscript e idx) (Ok v)
| pyeval_subscript_value_error env e idx m :
    pyevaluate env e (Error m) -> pyevaluate env (PySubscript e idx) (Error m)
| pyeval_subscript_index_error env e idx v m :
    pyevaluate env e (Ok v) -> pyevaluate env idx (Error m) ->
    pyevaluate env (PySubscript e idx) (Error m)
(** [==] は、文字列どうしの比較だけを扱う (ほかは、規則がなく stuck) *)
| pyeval_compare_eq env l r s1 s2 :
    pyevaluate env l (Ok (PyVStr s1)) -> pyevaluate env r (Ok (PyVStr s2)) ->
    pyevaluate env (PyCompare l PyEq r) (Ok (PyVBool (String.eqb s1 s2)))
| pyeval_compare_left_error env l op r m :
    pyevaluate env l (Error m) -> pyevaluate env (PyCompare l op r) (Error m)
| pyeval_compare_right_error env l op r v m :
    pyevaluate env l (Ok v) -> pyevaluate env r (Error m) ->
    pyevaluate env (PyCompare l op r) (Error m)
| pyeval_call env f a vf va r :
    pyevaluate env f (Ok vf) -> pyevaluate env a (Ok va) -> pycall vf va r ->
    pyevaluate env (PyCall f a) r
| pyeval_call_function_error env f a m :
    pyevaluate env f (Error m) -> pyevaluate env (PyCall f a) (Error m)
| pyeval_call_argument_error env f a vf m :
    pyevaluate env f (Ok vf) -> pyevaluate env a (Error m) ->
    pyevaluate env (PyCall f a) (Error m)
| pyeval_lambda env x body :
    pyevaluate env (PyLambda x body) (Ok (PyVClos env x body))
(** 条件は真偽値だけを扱う (ほかは、規則がなく stuck) *)
| pyeval_ifexp_true env test body orelse r :
    pyevaluate env test (Ok (PyVBool true)) -> pyevaluate env body r ->
    pyevaluate env (PyIfExp test body orelse) r
| pyeval_ifexp_false env test body orelse r :
    pyevaluate env test (Ok (PyVBool false)) -> pyevaluate env orelse r ->
    pyevaluate env (PyIfExp test body orelse) r
| pyeval_ifexp_error env test body orelse m :
    pyevaluate env test (Error m) ->
    pyevaluate env (PyIfExp test body orelse) (Error m)
| pyeval_letrec env fs i :
    i < length fs -> pyevaluate env (PyLetRec fs i) (Ok (PyVRec env fs i))

(** 式の列を左から右へ評価する *)
with pyevaluate_list : penv -> list pyexpr -> result (list pval) -> Prop :=
| pyeval_list_nil env : pyevaluate_list env [] (Ok [])
| pyeval_list_cons env e es v vs :
    pyevaluate env e (Ok v) -> pyevaluate_list env es (Ok vs) ->
    pyevaluate_list env (e :: es) (Ok (v :: vs))
| pyeval_list_head_error env e es m :
    pyevaluate env e (Error m) -> pyevaluate_list env (e :: es) (Error m)
| pyeval_list_tail_error env e es v m :
    pyevaluate env e (Ok v) -> pyevaluate_list env es (Error m) ->
    pyevaluate_list env (e :: es) (Error m)

(** 関数呼び出し。本体の環境は、引数 :: (関数群の名前) :: 捕捉した環境 *)
with pycall : pval -> pval -> result pval -> Prop :=
| pycall_raise m : pycall PyVRaise (PyVStr m) (Error m)
| pycall_clos cenv x body v r :
    pyevaluate ((x, v) :: cenv) body r -> pycall (PyVClos cenv x body) v r
| pycall_rec cenv fs i f x body v r :
    nth_error fs i = Some (PyDef f x body) ->
    pyevaluate ((x, v) :: rec_env cenv fs ++ cenv) body r ->
    pycall (PyVRec cenv fs i) v r.

(** トップレベルの文の列の実行。結果は、最後の環境か、例外。 *)
Inductive pyrun : penv -> pymodule -> result penv -> Prop :=
| pyrun_nil env : pyrun env [] (Ok env)
| pyrun_assign env x e v rest r :
    pyevaluate env e (Ok v) -> pyrun ((x, v) :: env) rest r ->
    pyrun env (PyAssign x e :: rest) r
| pyrun_assign_error env x e m rest :
    pyevaluate env e (Error m) -> pyrun env (PyAssign x e :: rest) (Error m)
| pyrun_defs env fs rest r :
    pyrun (rec_env env fs ++ env) rest r -> pyrun env (PyDefs fs :: rest) r.
