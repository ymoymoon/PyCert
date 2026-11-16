(** Python subset の構文。コンストラクタ名は、Python の [ast] モジュールのノード名
    (Name, Tuple, Subscript, Compare, IfExp, Call, Lambda) に [Py] を付けたものと同じ。
    ノードが 1 つの [ast] ノードに対応しないのは、[PyLetRec] だけ (コメント参照)。
    例外は、補助関数 [raise_] ([PyRuntimeRaise]) の呼び出し ([Call]) で表す。

    - 値を計算する部分は、すべて **式** (expression) で書く。
      [let] は [lambda] を作ってすぐ呼ぶ式 ([(lambda x: 本体)(値)])、分岐は [if] 式、
      例外は式として投げる。
    - 引数は常に 1 個 (カリー化)。
    - 局所変数は [PyLocal n]、グローバルは [PyGlobal g]。印字時に
      それぞれ [v<n>]、[g_<mangled g>] とすれば衝突しない。
    - **文** (statement) は、トップレベルの定義だけ。 *)
From Stdlib Require Import String ZArith List Bool.
From PyCert Require Import Common.
Import ListNotations.

Inductive pident : Type :=
| PyLocal  (n : nat)
| PyGlobal (g : global)
| PyRuntimeRaise.
  (* 出力の冒頭に定義する補助関数 [raise_] (Python の [raise] は文で、式にならないため):
       def raise_(m):
           raise Exception(m)
     [v<n>] / [g_<...>] のどちらとも衝突しない。 *)

Definition pident_eqb (x y : pident) : bool :=
  match x, y with
  | PyLocal n, PyLocal m => Nat.eqb n m
  | PyGlobal g, PyGlobal h => String.eqb g h
  | PyRuntimeRaise, PyRuntimeRaise => true
  | _, _ => false
  end.

(** 比較演算子。Python の [Compare] は [==] 以外も持つが、使うのは [==] だけ。 *)
Inductive pycmpop : Type :=
| PyEq.                                          (* == *)

Inductive pyexpr : Type :=
| PyName      (x : pident)                       (* Name: x *)
| PyNone                                         (* Constant: None *)
| PyInt       (n : Z)                            (* Constant: 整数リテラル *)
| PyStr       (s : string)                       (* Constant: 文字列リテラル *)
| PyTuple     (es : list pyexpr)                 (* Tuple: (e1, ..., en) *)
| PySubscript (e idx : pyexpr)                   (* Subscript: e[idx] *)
| PyCompare   (left : pyexpr) (op : pycmpop) (right : pyexpr)
                                                 (* Compare: left == right (比較は 1 つだけ) *)
| PyCall      (f a : pyexpr)                     (* Call: f(a) (引数は 1 個) *)
| PyLambda    (x : pident) (body : pyexpr)       (* Lambda: (lambda x: body) (引数は 1 個) *)
| PyIfExp     (test body orelse : pyexpr)        (* IfExp: (body if test else orelse) *)
| PyLetRec (fs : list pydef) (i : nat)
    (* 相互再帰する関数の群を作り、i 番目の関数を返す式。
       名前が兄弟の式と衝突しないよう、すぐ呼ぶ lambda の中に閉じ込めて印字する:
       (lambda: ((f0 := lambda x0: body0), (f1 := lambda x1: body1))[i])() *)
with pydef : Type :=
| PyDef (name param : pident) (body : pyexpr).   (* name = lambda param: body *)

(** トップレベルの文 *)
Inductive pystmt : Type :=
| PyAssign (x : pident) (e : pyexpr)             (* x = e *)
| PyDefs   (fs : list pydef).                    (* 相互再帰するグローバル関数の群 *)

Definition pymodule := list pystmt.
