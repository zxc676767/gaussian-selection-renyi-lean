import Run18TailZoneChoose
import Run18TailZoneFind

/-! The decision returns a pair of identical counts for a unique orbit and consecutive counts at a tie. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

variable {a : ℝ} {d l : ℕ} {q : Fin (n+1) → ℝ} {S : Finset (Fin n)}

open scoped Classical

def tailzone18Rows (n : ℕ) (ε u h : ℝ) : ℕ × ℕ :=
  let m := centerlaw18M u h
  let d := tailzone18Find n m
  if tailzone18Near n d ε m then
    if tailbr18W d (1+u) h < tailbr18W (d+1) (1+u) h then (d,d)
    else if tailbr18W (d+1) (1+u) h < tailbr18W d (1+u) h then (d+1,d+1)
    else (d,d+1)
  else (rung18Index n m,rung18Index n m)

def tailzone18Valid (n : ℕ) (a h : ℝ) (z : ℕ × ℕ) :=
  0 < z.1 ∧ z.2 ≤ n ∧
  ((z.2 = z.1 ∧ tailflat18Class n a h z.1) ∨
    (z.2 = z.1+1 ∧ tailbr18Tie n z.1 z.2 a h))

theorem tailzone18_decide [NeZero n] {ε : ℝ} (hp : 0 < centerlaw18M u h)
    (hl : (¬ ∃ d, tailzone18Near n d ε (centerlaw18M u h)) →
      tailflat18Class n (1+u) h (rung18Index n (centerlaw18M u h)))
    (hr : ∀ d, tailzone18Near n d ε (centerlaw18M u h) → tailzone18Pick n d (1+u) h) :
    tailzone18Valid n (1+u) h (tailzone18Rows n ε u h) := by
  unfold tailzone18Rows
  dsimp only
  split_ifs with h1 h2 h3
  · have hw := hr _ h1
    rw [tailzone18Pick,if_pos h2] at hw
    exact ⟨h1.1,h1.2.1.le,Or.inl ⟨rfl,hw⟩⟩
  · have hw := hr _ h1
    rw [tailzone18Pick,if_neg h2,if_pos h3] at hw
    exact ⟨Nat.succ_pos _,h1.2.1,Or.inl ⟨rfl,hw⟩⟩
  · have hw := hr _ h1
    rw [tailzone18Pick,if_neg h2,if_neg h3] at hw
    exact ⟨h1.1,h1.2.1,Or.inr ⟨rfl,hw⟩⟩
  have ht := (rung18_first (NeZero.pos n) hp).1
  exact ⟨ht.1,ht.2,Or.inl ⟨rfl,hl (mt (tailzone18_find_iff hp).mpr h1)⟩⟩

end Selection
