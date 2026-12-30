import Full10Direct
import Full10Anchor
import Full10Main
import Full10Pade34

/-! Exact reduction for the integrated-curvature route. This isolates
the analytic task left in the low-order range. The all-orders route
excludes this obstruction directly by the cutoff theorem. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {α h t : ℝ}

def Full10Obstruction (α h : ℝ) (p v : Fin n → ℝ) (t : ℝ) : Prop :=
  let M := gaussianM p v
  let β := α-1
  PriceSolution α h p v ∧ 1/35 < β ∧ β ≤ 1/11 ∧
  M 0 < 11/3 ∧ β*h < α*10.3 ∧
  0 < t ∧ t ≤ 2*M t ∧ t < 10 ∧ 1.46 < M t ∧ M t < 5 ∧
  (M t < 3 ∨ M t-t < 13/5) ∧ (M t < 3.75 ∨ M t-t < 1.25) ∧
  1/5.1 ≤ deriv M t ∧ deriv M t < 1 ∧ deriv M t = β*(M t)^2 ∧
  log (1+β*t*M t)/β ≤ logGap (gaussianJ p v) t ∧
  2*(deriv M t)^2 ≤ M t * deriv (deriv M) t

theorem full10_obstruction (ha : 1 < α) (hb : α ≤ 12/11)
    (hs : PriceSolution α h p v) (ht : 0 < t) (hu : gaussianM p v t ≤ 5)
    (he : deriv (gaussianM p v) t = (α-1)*(gaussianM p v t)^2)
    (hl : log (1+(α-1)*t*gaussianM p v t)/(α-1) ≤ logGap (gaussianJ p v) t)
    (hbad : 2*(deriv (gaussianM p v) t)^2 ≤ gaussianM p v t*deriv (deriv (gaussianM p v)) t) :
    Full10Obstruction α h p v t := by
  have hβ : 1/35 < α-1 := lt_of_not_ge fun h => (hs.full10_35 ha h t ht hu he hl).not_le hbad
  have hb' : α-1 ≤ 1/11 := by linarith only [hb]
  have h0 : gaussianM p v 0 < 11/3 :=
    lt_of_not_ge fun h => (hs.full10_axis h t ht hu he hl).not_le hbad
  have hh : (α-1)*h < α*10.3 := by
    by_contra! hr
    exact h0.not_le (hs.gap8_entropy_score ha
      ((mul_le_mul_of_nonneg_left short9_axis_threshold (zero_lt_one.trans ha).le).trans hr))
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨i,hi,hv'⟩ := hs.top
  have hx : t/2 ≤ gaussianM p v t := by
    simpa [gaussianM,hv'] using gaussianJ_slope hs.law hi v (-t)
  have h1 : gaussianM p v t < 3 ∨ gaussianM p v t-t < 13/5 := by
    by_contra! hr
    have hd := short9_inner_gap hs.law (fun j hj => (hv j hj).1) hs.top ht.le hr.1 hr.2
    linarith only [hd,hbad]
  have h2 : gaussianM p v t < 3.75 ∨ gaussianM p v t-t < 1.25 := by
    by_contra! hr
    have hd := short9_dual_four hs.law (fun j hj => (hv j hj).1) hs.top ht.le hr.1 hu hr.2
    linarith only [hd,hbad]
  have hd := gaussianM_deriv_lt_one hs.law v t
  have hm : gaussianM p v t < 5 := by
    by_contra! hr
    have hy : gaussianM p v t-t ≤ 5/4 := by
      rcases h2 with h|h <;> linarith only [h,hr]
    have hl1 := gaussian_long_gap hs.law (fun j hj => (hv j hj).1) hs.top t hr hy
    have hl2 := long_contact_conflict ht (gaussianM_pos hs.law v t) (sub_pos.mpr ha)
      (he.symm.trans_lt hd)
    exact (hl1.trans hl2).not_le hl
  obtain ⟨hc,hmin⟩ := hs.full10_anchor11 hb' ht.le he.le
  exact ⟨hs,hβ,hb',h0,hh,ht,by linarith only [hx],by linarith only [hx,hm],
    hmin,hm,h1,h2,hc,hd,he,hl,hbad⟩

theorem full10_analytic_reduction [NeZero n] (ha : 1 < α) (hb : α ≤ 12/11)
    (hp : Law p) (he : entropy α p = h) (hr : ∀ v t, ¬Full10Obstruction α h p v t) :
    Full10Levels α h p := by
  apply full10_levels ha hp he
  intro v hs t ht hu hc hl
  exact lt_of_not_ge fun h => hr v t (full10_obstruction ha hb hs ht hu hc hl h)

theorem full10_no_obstruction (hc : Full10Theorem209) : ¬Full10Obstruction α h p v t := by
  rintro ⟨hs,_,_,_,_,ht,_,_,_,hu,_,_,_,_,he,hl,hbad⟩
  exact (hs.full10_window (full10_test_iff.mpr hc) t ht hu.le he hl).not_le hbad

theorem full10_levels_11 [NeZero n] (hc : Full10Theorem209) (ha : 1 < α)
    (hb : α ≤ 12/11) (hp : Law p) (he : entropy α p = h) : Full10Levels α h p :=
  full10_analytic_reduction ha hb hp he fun _ _ => full10_no_obstruction hc

variable {β x : ℝ}

theorem full10_long34 (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0)
    (hb : 0 < β) (hb' : β ≤ 1/34)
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
  rcases le_total (gaussianM p v x*x) 34 with h20|h20
  · have h := full10_v_pade hb hb' (show 0 < gaussianM p v x*x by linarith only [he'])
    rw [show β*(gaussianM p v x*x) = β*x*gaussianM p v x by ring] at h
    refine lt_of_le_of_lt (hk.trans ?_) h
    rcases le_total m x with hmx|hmx
    · exact full10_v_negative hm hu hmx h20 hr
    exact full10_v_positive hm hu (sub_nonneg.mpr hmx) hy hr he
  have h := full10_pade34 hb hb' h20
  rw [show β*(gaussianM p v x*x) = β*x*gaussianM p v x by ring] at h
  refine lt_of_le_of_lt (hk.trans ?_) h
  rcases le_total m x with hmx|hmx
  · obtain ⟨i,hi,hv'⟩ := ht
    have hh : x/2 ≤ m := by simpa [m,gaussianM,hv'] using gaussianJ_slope hp hi v (-x)
    exact short9_amp_negative hm hu hmx hh hr
  exact short9_amp_positive hm hu (sub_nonneg.mpr hmx) hy hr he

theorem full10_obstruction_score (ho : Full10Obstruction α h p v t) (hb : α-1 ≤ 1/34) :
    gaussianM p v t < 3.75 := by
  obtain ⟨hs,hβ,_,_,_,_,_,_,_,hu,_,h2,_,_,_,hl,_⟩ := ho
  by_contra! hm
  obtain ⟨_,_,_,hv⟩ := hs.price
  have hy : gaussianM p v t-t ≤ 5/4 := by
    rcases h2 with hr|hr <;> linarith only [hr,hm]
  exact (full10_long34 hs.law (fun i hi => (hv i hi).1) hs.top
    (show 0 < α-1 by linarith only [hβ]) hb hm hu.le hy).not_le hl

end Selection
