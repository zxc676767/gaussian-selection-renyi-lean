import Bound11Swap
import Rank8Orbits

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open SharpGap Finset
variable {p : Fin 3 → ℝ} {α h : ℝ}

theorem bound11_full (ha : 1 < α) (ht : α < triadOrder) (hh : bound11Floor α ≤ h)
    (hp : Law p) (he : entropy α p = h) : (positiveSupport p).card = 3 := by
  have hu : (positiveSupport p).card ≤ 3 := by simpa using (positiveSupport p).card_le_univ
  by_contra hn
  have hl : ((positiveSupport p).card : ℝ) ≤ 2 := by exact_mod_cast (by omega : (positiveSupport p).card ≤ 2)
  exact (bound11_almost ha ht).not_le (hh.trans (he.symm.trans_le ((entropy_le_log_support hp ha).trans
    (log_le_log (Nat.cast_pos.mpr (support_pos hp)) hl))))

theorem bound11_separate (ha : 1 < α) (hp : Law p) (hn : (positiveSupport p).card = 3)
    (he : entropy α p < log 3) (hx : rankUpper p) (hl : smallEnd p) : False := by
  have hrep : ¬ Set.InjOn p (positiveSupport p : Set (Fin 3)) := by
    intro hinj
    have hc : (positiveMasses p).card = 3 := (card_image_iff.mpr hinj).trans hn
    have := hx.1
    omega
  unfold Set.InjOn at hrep
  push_neg at hrep
  obtain ⟨i,hi,j,_,hij,hne⟩ := hrep
  have hall (k : Fin 3) : p k = p i := by
    rcases lt_trichotomy (p k) (p i) with h|h|h
    · exact (hx.2 k i h ⟨i,j,hne,rfl,hij.symm⟩).elim
    · exact h
    exact ((smallEnd_no_repeat hl).2 i j k (mem_positiveSupport.mp hi) hne hij h).elim
  have hmass : 3*p i = 1 := by
    have hp' := hp.2
    rw [show (∑ k, p k) = ∑ _ : Fin 3, p i from sum_congr rfl fun k _ => hall k] at hp'
    simpa using hp'
  have hE := (entropy_eq_log_support_iff hp ha).mpr (by
    intro k _
    rw [hall k,hn]
    norm_num
    linarith)
  rw [hn] at hE
  exact he.ne (by simpa using hE)

end Selection
