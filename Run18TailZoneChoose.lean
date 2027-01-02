import Run18TailTieCount

/-! Strict inequality selects the corresponding orbit. Equality preserves exactly the two adjacent orbits. -/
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

theorem tailzone18_left [NeZero n] (hd : 0 < d) (hdn : d ≤ n)
    (hl : 0 < l) (hln : l ≤ n) (ha : 1 < 1+u) (hh : h ∈ Ioo 0 (log 2))
    (ht : tailbr18Pair n d l (1+u) h) (hs : tailbr18W d (1+u) h < tailbr18W l (1+u) h) :
    tailflat18Class n (1+u) h d := by
  have hw := (tailbr18_compare hd hdn hl hln ha hh ht).2
  apply tailflat18_class ha hh hd
  intro p hp
  exact (ht p hp).resolve_right fun he => hs.not_le (hw.mp ⟨p,hp,he⟩)

def tailzone18Pick (n d : ℕ) (a h : ℝ) : Prop :=
  if tailbr18W d a h < tailbr18W (d+1) a h then tailflat18Class n a h d
  else if tailbr18W (d+1) a h < tailbr18W d a h then tailflat18Class n a h (d+1)
  else tailbr18Tie n d (d+1) a h

theorem tailzone18_choose [NeZero n] (hd : 0 < d) (hn : d < n)
    (ha : 1 < 1+u) (hh : h ∈ Ioo 0 (log 2))
    (ht : tailbr18Pair n d (d+1) (1+u) h) : tailzone18Pick n d (1+u) h := by
  unfold tailzone18Pick
  split_ifs with h1 h2
  · exact tailzone18_left hd hn.le (Nat.succ_pos d) hn ha hh ht h1
  · exact tailzone18_left (Nat.succ_pos d) hn hd hn.le ha hh
      (fun p hp => (ht p hp).symm) h2
  exact (tailbr18_tie hd hn.le (Nat.succ_pos d) hn ha hh ht).mpr
    (le_antisymm (not_lt.mp h2) (not_lt.mp h1))

end Selection
