import Wr9Bern

namespace Selection

def wr9Fold (a b : ℤ) (r : List ℤ × List ℤ) :
    List ℤ → List ℤ × List ℤ
  | [] => r
  | z::xs =>
    let q := wr9Fold a b r xs
    (wr9Add (wr9Scale z q.2) (wr9Linear a b q.1),wr9Linear 1000 1000 q.2)

theorem wr9_split (a b : ℤ) (u v : List ℤ) :
    wr9Pair a b 1000 (u++v) = wr9Fold a b (wr9Pair a b 1000 v) u := by
  induction u with
  | nil => rfl
  | cons z u ih =>
    simp only [List.cons_append,wr9Pair,wr9Fold,ih]

theorem wr9_block {a b : ℤ} {u v : List ℤ} {s r : List ℤ × List ℤ}
    (hr : wr9Pair a b 1000 v = r) (hs : wr9Fold a b r u = s) :
    wr9Pair a b 1000 (u++v) = s := by
  rw [wr9_split,hr,hs]

end Selection
