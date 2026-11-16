(** Python subset の構文。各ノードが Python の構文 1 つに 1 対 1 で印字できる。

    - [lambda] は持たない。クロージャは直前の [def] に巻き上げる。
    - 引数は常に 1 個 (カリー化)。
    - 局所変数は [PyLocal n]、グローバルは [PyGlobal g]。印字時に
      それぞれ [v<n>]、[g_<mangled g>] とすれば衝突しない。 *)
From Stdlib Require Import String ZArith List Bool.
From PyCert Require Import Common.
Import ListNotations.

Inductive pident : Type :=
| PyLocal  (n : nat)
| PyGlobal (g : global).

Definition pident_eqb (x y : pident) : bool :=
  match x, y with
  | PyLocal n, PyLocal m => Nat.eqb n m
  | PyGlobal g, PyGlobal h => String.eqb g h
  | _, _ => false
  end.

Inductive pyexpr : Type :=
| PyName  (x : pident)                          (* x *)
| PyNone                                        (* None *)
| PyInt   (n : Z)                               (* 整数リテラル *)
| PyCon   (tag : global) (args : list pyexpr)    (* ("tag", a1, ..., an) *)
| PyField (e : pyexpr) (i : nat)                 (* e[i]、i >= 1 *)
| PyCall  (f a : pyexpr).                        (* f(a) *)

Inductive pystmt : Type :=
| PyAssign (x : pident) (e : pyexpr)             (* x = e *)
| PyDefs   (fs : list pdef)                     (* 連続する def 群 (相互再帰可) *)
| PyIfCon  (e : pyexpr) (tag : global) (t f : list pystmt)
                                               (* if e[0] == "tag": t else: f *)
| PyReturn (e : pyexpr)                          (* return e *)
| PyRaise  (msg : string)                       (* raise Exception("msg") *)
with pdef : Type :=
| PyDef (name param : pident) (body : list pystmt). (* def name(param): body *)

Definition pymodule := list pystmt.
