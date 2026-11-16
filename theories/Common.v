(** 共通定義: 識別子と、エラーを含む評価結果 *)
From Stdlib Require Import String.

(** Rocq の GlobRef に対応する抽象的な名前。等価判定が決定可能であればよい。 *)
Definition global := string.

(** 評価結果。[Error] は MiniML の [MLexn] / Python の [raise] に対応する。 *)
Inductive result (A : Type) : Type :=
| Ok  (a : A)
| Error (msg : string).
Arguments Ok {A} a.
Arguments Error {A} msg.

Definition map_result {A B} (f : A -> B) (r : result A) : result B :=
  match r with Ok a => Ok (f a) | Error m => Error m end.
