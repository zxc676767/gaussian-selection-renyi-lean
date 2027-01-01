import Stable11Closed
import Class15Bridge

noncomputable section
open Set Real Filter
open scoped Topology
namespace Selection

def cap15Floor : ℝ := -log (4/5)
def cap15Size : ℕ := stable11Limit 3 1.135 cap15Floor

theorem cap15_pos : 0 < cap15Floor := neg_pos.mpr (log_neg (by norm_num) (by norm_num))

theorem cap15_three : 3 ≤ cap15Size := (le_max_left 3 3).trans (le_max_left _ _)

theorem cap15_lower {α : ℝ} (ha : 1 < α) :
    cap15Floor ≤ binary10Edge α (4/5) := by
  let a : ℝ := 4/5
  have hp : 0 < a := by norm_num [a]
  have hq : 0 < 1-a := by norm_num [a]
  have he : powerProfile 1 α a ≤ a^(α-1) := by
    have h := Real.rpow_le_rpow hq.le (show 1-a ≤ a by norm_num [a]) (sub_nonneg.mpr ha.le)
    simp only [powerProfile,Nat.cast_one,div_one,one_mul]
    rw [show a^α = a*a^(α-1) by rw [Real.rpow_sub_one hp.ne',mul_div_cancel₀ _ hp.ne'],
        show (1-a)^α = (1-a)*(1-a)^(α-1) by
          rw [Real.rpow_sub_one hq.ne',mul_div_cancel₀ _ hq.ne']]
    linarith only [mul_le_mul_of_nonneg_left h hq.le]
  have hn : 0 < powerProfile 1 α a := by
    simp only [powerProfile,Nat.cast_one,div_one,one_mul]
    positivity
  have ht := Real.log_le_log hn he
  rw [Real.log_rpow hp] at ht
  change -log a ≤ log (powerProfile 1 α a)/(1-α)
  rw [le_div_iff_of_neg (sub_neg.mpr ha)]
  linarith only [ht]

variable {α h : ℝ} {n : ℕ} [NeZero n]

theorem cap15_necessary (hw : Triad12Full) (ha : 1 < α) (he : Orbit11Exception n α h) :
    Open15Case n α h := by
  obtain ⟨p,⟨hp,he,hm⟩,h3⟩ := he
  have hl : IsLocalMinOn gaussianWidth (full10Face α h p) p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  exact (class15_exception hw ha hp he hl h3).1

theorem cap15_stable (hw : Triad12Full) (ha : 1 < α)
    {d : ℕ} [NeZero d] (hd : cap15Size ≤ d) (hn : d ≤ n) :
    Orbit11Exception n α h ↔ Orbit11Exception d α h := by
  have aux (hl : 1.135 < α) (hu : h ∈ Ioo (binary10Edge α (4/5)) (log 3-0.00000036)) :
      Orbit11Exception n α h ↔ Orbit11Exception d α h :=
    gaussian_stable11_exception (k := 3) (a := 1.135) (by norm_num) hl.le cap15_pos
      ((cap15_lower ha).trans hu.1.le) (by push_cast; linarith only [hu.2]) hd hn
  constructor
  · intro e
    have h := cap15_necessary hw ha e
    exact (aux h.2.1.1 h.2.2).mp e
  intro e
  have h := cap15_necessary hw ha e
  exact (aux h.2.1.1 h.2.2).mpr e

end Selection
