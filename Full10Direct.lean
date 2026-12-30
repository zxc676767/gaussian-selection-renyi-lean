import Full10Small
import Full10Bridge
import Full10Pade

/-! Combining directional curvature and logarithm estimates, without
invoking any translated cutoff tests. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {α β h x : ℝ}

theorem full10_long35 (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0)
    (hb : 0 < β) (hb' : β ≤ 1/35)
    (hm : 3.75 ≤ gaussianM p v x) (hu : gaussianM p v x ≤ 5)
    (hy : gaussianM p v x - x ≤ 5/4) :
    logGap (gaussianJ p v) x < log (1+β*x*gaussianM p v x)/β := by
  let m := gaussianM p v x
  let r := m/gaussianOmega (m-x)
  have he : r * gaussianOmega (m-x) = m := div_mul_cancel₀ _ (gaussianOmega_pos _).ne'
  obtain ⟨hr,hk⟩ := tilt_power_bound hp hv ht (x := x) (by linarith only [hm,hy]) rfl he
  have hx' : 2.5 ≤ x := by linarith only [hm,hy]
  have he' : 9 ≤ gaussianM p v x*x := by
    linarith only [mul_le_mul hm hx' (by norm_num) (gaussianM_pos hp v x).le]
  rcases le_total (gaussianM p v x*x) 20 with h20|h20
  · have h := full10_u_pade hb hb' (show 0 < gaussianM p v x*x by linarith only [he'])
    rw [show β*(gaussianM p v x*x) = β*x*gaussianM p v x by ring] at h
    refine lt_of_le_of_lt (hk.trans ?_) h
    rcases le_total m x with hmx|hmx
    · exact full10_u_negative hm hu hmx h20 hr
    exact full10_u_positive hm hu (sub_nonneg.mpr hmx) hy hr he
  have h := full10_pade35 hb hb' h20
  rw [show β*(gaussianM p v x*x) = β*x*gaussianM p v x by ring] at h
  refine lt_of_le_of_lt (hk.trans ?_) h
  rcases le_total m x with hmx|hmx
  · obtain ⟨i,hi,hv'⟩ := ht
    have hh : x/2 ≤ m := by simpa [m,gaussianM,hv'] using gaussianJ_slope hp hi v (-x)
    exact short9_amp_negative hm hu hmx hh hr
  exact short9_amp_positive hm hu (sub_nonneg.mpr hmx) hy hr he

theorem PriceSolution.full10_35 (hs : PriceSolution α h p v) (ha : 1 < α)
    (hb : α-1 ≤ 1/35) : Full10Window α p v := by
  intro t ht hu he hlog
  have hm := (hs.full10_force35 hb ht.le he.le).le
  obtain ⟨_,_,_,hv⟩ := hs.price
  have hy : 1.25 ≤ gaussianM p v t-t := by
    by_contra! h
    exact (full10_long35 hs.law (fun i hi => (hv i hi).1) hs.top (sub_pos.mpr ha) hb
      hm hu (by linarith only [h])).not_le hlog
  linarith only [short9_dual_four hs.law (fun i hi => (hv i hi).1) hs.top ht.le hm hu hy]

theorem full10_levels_35 [NeZero n] (ha : 1 < α) (hb : α ≤ 36/35)
    (hp : Law p) (he : entropy α p = h) : Full10Levels α h p :=
  full10_levels ha hp he (fun _ hs => hs.full10_35 ha (by linarith only [hb]))

end Selection
