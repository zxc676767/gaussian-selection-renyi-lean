import Jump18Reverse
import Jump18Support

/-! An elementary, order-uniform upper limit for the first-dimension test. -/
noncomputable section
open Real Set Finset
namespace Selection

def jump18Cap (a : ℝ) : ℕ :=
  let x := rankR (a-1)
  1 + ⌊x*√(2*π)*exp (x^2/2)⌋₊

theorem jump18_rank (x : ℝ) : rankN x ≤ ⌊x*√(2*π)*exp (x^2/2)⌋₊ := by
  suffices h : ∀ j : ℕ, j = 0 ∨ 0 < j ∧ rankMean j ≤ x →
      j ≤ ⌊x*√(2*π)*exp (x^2/2)⌋₊ from h _ (rankN_exact x)
  intro j hj
  rcases hj with rfl|⟨hj,hx⟩
  · exact Nat.zero_le _
  have hm : gaussianM (nearUniform j) 0 (-0) ≤ x := by simpa [rankMean] using hx
  have hs : (univ : Finset (Fin j)) ⊆ positiveSupport (nearUniform j) :=
    fun i _ => mem_positiveSupport.mpr (nearUniform_pos hj i)
  have hc := compact_label_bound (nearUniform_law hj) hm hs (by simp)
  apply Nat.le_floor
  simpa using hc

theorem jump18_cap (a : ℝ) : cut18Dim a ≤ jump18Cap a := by
  apply Nat.add_le_add_left
  exact jump18_rank _

open scoped Classical in
def jump18Roster (strict : Bool) (a α : ℝ) :=
  (Finset.range (jump18Cap a)).filter (fun i => Jump18Test strict (i+1) α)

variable {a α : ℝ} {n : ℕ} [NeZero n]

theorem jump18_roster_iff (strict : Bool) (ha : 1 < a) (hh : a ≤ α) (i : ℕ) :
    i ∈ jump18Roster strict a α ↔ i+1 ≤ jump18Cap a ∧ Jump18Reversal strict (i+1) α := by
  classical
  rw [jump18Roster,Finset.mem_filter,Finset.mem_range,jump18_test strict (ha.trans_le hh)]
  rfl

theorem jump18_hit (strict : Bool) (ha : 1 < a) (hh : a ≤ α)
    (hr : Jump18Reversal strict n α) :
    ∃ i ∈ jump18Roster strict a α, i+1 ≤ n := by
  obtain ⟨i,hi,hn⟩ := jump18_witness strict ha hh hr
  obtain ⟨hd,hr'⟩ := (jump18_search_iff strict ha hh i).mp hi
  exact ⟨i,(jump18_roster_iff strict ha hh i).mpr ⟨hd.trans (jump18_cap a),hr'⟩,hn⟩

end Selection

