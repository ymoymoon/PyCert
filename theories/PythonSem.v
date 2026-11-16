(** Python subset の big-step 意味論。

    環境は不変の連想リスト (先頭から検索)。[def] 群は再帰クロージャ群として扱う。
    これは Python 本来の「関数スコープ + 参照捕捉」に対する簡易モデルで、
    次のサイドコンディションを翻訳器が満たすことで正当化される:
    (1) 1 つの実行経路で同じ変数に 2 度代入しない (fresh な [PyLocal] を使う)
    (2) 変数は使用より前に定義される ([def] 群内の相互参照を除く) *)
From Stdlib Require Import String ZArith List Bool.
From PyCert Require Import Common Python.
Import ListNotations.

Inductive pval : Type :=
| PyVTuple (tag : global) (vs : list pval)
| PyVInt   (n : Z)
| PyVNone
| PyVRec   (env : list (pident * pval)) (fs : list pdef) (i : nat).
  (* def 群の i 番目の関数。env は def 時点の環境。 *)

Definition penv := list (pident * pval).

Fixpoint plookup (x : pident) (env : penv) : option pval :=
  match env with
  | [] => None
  | (y, v) :: r => if pident_eqb x y then Some v else plookup x r
  end.

(** def 群が束縛する名前 → 再帰クロージャ *)
Definition rec_env (env : penv) (fs : list pdef) : penv :=
  map (fun jf => match snd jf with PyDef f _ _ => (f, PyVRec env fs (fst jf)) end)
      (combine (seq 0 (length fs)) fs).

(** 文の実行結果 *)
Inductive pout : Type :=
| OFall  (env : penv)       (* 最後まで実行 (環境が拡張される) *)
| ORet   (v : pval)         (* return *)
| ORaise (msg : string).    (* 例外 *)

(** 関数本体の結果: return が無ければ None を返す *)
Definition ret_of (o : pout) : result pval :=
  match o with
  | ORet v => Ok v
  | OFall _ => Ok PyVNone
  | ORaise m => Error m
  end.

Inductive pev : penv -> pyexpr -> result pval -> Prop :=
| pev_name env x v :
    plookup x env = Some v -> pev env (PyName x) (Ok v)
| pev_none env : pev env PyNone (Ok PyVNone)
| pev_int env n : pev env (PyInt n) (Ok (PyVInt n))
| pev_con env tag args r :
    pevl env args r -> pev env (PyCon tag args) (map_result (PyVTuple tag) r)
| pev_field_ok env e i tag vs v :
    pev env e (Ok (PyVTuple tag vs)) -> 0 < i -> nth_error vs (pred i) = Some v ->
    pev env (PyField e i) (Ok v)
| pev_field_err env e i m :
    pev env e (Error m) -> pev env (PyField e i) (Error m)
| pev_call_ok env f a vf va r :
    pev env f (Ok vf) -> pev env a (Ok va) -> pcall vf va r ->
    pev env (PyCall f a) r
| pev_call_ferr env f a m :
    pev env f (Error m) -> pev env (PyCall f a) (Error m)
| pev_call_aerr env f a vf m :
    pev env f (Ok vf) -> pev env a (Error m) -> pev env (PyCall f a) (Error m)

with pevl : penv -> list pyexpr -> result (list pval) -> Prop :=
| pevl_nil env : pevl env [] (Ok [])
| pevl_cons_ok env e es v vs :
    pev env e (Ok v) -> pevl env es (Ok vs) -> pevl env (e :: es) (Ok (v :: vs))
| pevl_cons_err1 env e es m :
    pev env e (Error m) -> pevl env (e :: es) (Error m)
| pevl_cons_err2 env e es v m :
    pev env e (Ok v) -> pevl env es (Error m) -> pevl env (e :: es) (Error m)

(** 関数呼び出し。本体の環境は 引数 :: def 群 :: 捕捉環境 *)
with pcall : pval -> pval -> result pval -> Prop :=
| pcall_rec cenv fs i f x body v o :
    nth_error fs i = Some (PyDef f x body) ->
    pexec_block ((x, v) :: rec_env cenv fs ++ cenv) body o ->
    pcall (PyVRec cenv fs i) v (ret_of o)

with pexec : penv -> pystmt -> pout -> Prop :=
| px_assign_ok env x e v :
    pev env e (Ok v) -> pexec env (PyAssign x e) (OFall ((x, v) :: env))
| px_assign_err env x e m :
    pev env e (Error m) -> pexec env (PyAssign x e) (ORaise m)
| px_defs env fs :
    pexec env (PyDefs fs) (OFall (rec_env env fs ++ env))
| px_if_then env e tag vs t f o :
    pev env e (Ok (PyVTuple tag vs)) -> pexec_block env t o ->
    pexec env (PyIfCon e tag t f) o
| px_if_else env e tag tag' vs t f o :
    pev env e (Ok (PyVTuple tag' vs)) -> tag' <> tag -> pexec_block env f o ->
    pexec env (PyIfCon e tag t f) o
| px_if_err env e tag t f m :
    pev env e (Error m) -> pexec env (PyIfCon e tag t f) (ORaise m)
| px_return_ok env e v :
    pev env e (Ok v) -> pexec env (PyReturn e) (ORet v)
| px_return_err env e m :
    pev env e (Error m) -> pexec env (PyReturn e) (ORaise m)
| px_raise env m :
    pexec env (PyRaise m) (ORaise m)

with pexec_block : penv -> list pystmt -> pout -> Prop :=
| pb_nil env : pexec_block env [] (OFall env)
| pb_cons_fall env s ss env' o :
    pexec env s (OFall env') -> pexec_block env' ss o ->
    pexec_block env (s :: ss) o
| pb_cons_stop env s ss o :
    pexec env s o -> (forall env', o <> OFall env') ->
    pexec_block env (s :: ss) o.
