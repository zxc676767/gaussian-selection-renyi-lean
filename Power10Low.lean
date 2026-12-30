import Power10Poly
import Power10Extra

/-! Translate the scalar comparison back to Mills moments.
A common tangent at curvature 3/5 works for every score in this range. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection

set_option maxHeartbeats 1600000

def power10Small (m t : ℝ) :=
  m*wr9R t + (-3*m^2+2.4)*millsQ t + (3*m^3-1.8*m)*millsL t + (2.4-0.6*m^2-m^4)

theorem power10_small_expansion (m t : ℝ) :
    power10Small m t = m*(millsL t-m)^3 + 2.4*(millsL t-m)^2 +
      (m*(gaussianOmega t*millsQ t) + (3*m*(millsL t-m)+2.4)*(1-millsV t)) := by
  have h := power10_expansion m t
  unfold power10Obj millsQ at h
  unfold power10Small millsQ
  linarith only [h]

theorem power10_lift {m a d t η : ℝ} (hm : 0 ≤ m) (hη : 0 ≤ η)
    (ha : 1 ≤ a) (ht : a ≤ t) (hd : d = m - millsL a)
    (hb : power10Budget m d ≤ 1.675)
    (hs : ∀ z : ℝ, 0 ≤ z → m*(4.635+4.12*z-3*m)+2.4 -
        η*(0.85*(z-m+1.28+d)-0.45*z^2) ≤ (1.675-power10Budget m d)*power10P z) :
    m*(gaussianOmega t*millsQ t)+(3*m*(millsL t-m)+2.4)*(1-millsV t) -
        η*power10Extra a t ≤ 1.675-power10Budget m d := by
  have ht1 := ha.trans ht
  have hz : 0 ≤ millsL t-1.28 :=
    sub_nonneg.mpr (power10_l_one.trans (millsL_strict.monotone ht1))
  have hv := sub_nonneg.mpr (millsV_lt_one t).le
  have hu := mul_le_mul_of_nonneg_right (hs _ hz) hv
  have hb' := mul_le_mul_of_nonneg_left (power10_barrier ht1).le (sub_nonneg.mpr hb)
  have hw := mul_le_mul_of_nonneg_left (power10_vlower ht1)
    (mul_nonneg hm (gaussianOmega_pos t).le)
  have hx : 0 ≤ power10X a t := sub_nonneg.mpr (millsL_strict.monotone ht)
  have hX : power10X a t ≤ millsL t-1.28 := sub_le_sub_left
    (power10_l_one.trans (millsL_strict.monotone ha)) _
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hX 2) (mul_nonneg hη hv)
  rw [hd] at hu hb' ⊢
  unfold power10Extra
  unfold power10X at hq ⊢
  unfold millsQ
  unfold millsV at hu hb' hw hq ⊢
  linarith only [hu,hb',hw,hq]

theorem power10_adjustment {m a d : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 6.3)
    (ha : 1 ≤ a) (hd : d = m - millsL a) (hl : 0 ≤ d) (hu : d ≤ 0.53) :
    ∃ η : ℝ, 0 ≤ η ∧ η ≤ m*1.22+(2.4-3*m*d) ∧
      ∀ t : ℝ, a ≤ t →
      m*(gaussianOmega t*millsQ t)+(3*m*(millsL t-m)+2.4)*(1-millsV t) -
        η*power10Extra a t ≤ 1.675-power10Budget m d := by
  have hb := power10_budget_bound hm hl hu
  rcases le_total m 3 with h|h
  · have h1 : 1.28 ≤ m-d := by
      linarith only [hd,power10_l_one.trans (millsL_strict.monotone ha)]
    obtain ⟨η,hη,hη',hs⟩ := power10_poly hm h hl hu h1
    have hc : power10Budget m d ≤ 1.675 := by
      linarith only [hb,hm',sq_nonneg (d-0.455)]
    exact ⟨η,hη,hη',fun t ht => power10_lift hm hη ha ht hd hc hs⟩
  refine ⟨0,le_rfl,?_,?_⟩
  · linarith only [hm',mul_le_mul_of_nonneg_left hu hm]
  intro t _
  rcases le_total m 4 with h4|h4
  · linarith only [hb,h4,sq_nonneg (d-0.455),short9_inner_correction h t,millsV_lt_one t]
  linarith only [hb,hm',sq_nonneg (d-0.455),
    short9_dual_correction (show 3.75 ≤ m by linarith only [h4]) t,millsV_lt_one t]

theorem power10_adjusted {m a d : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 6.3)
    (ha : 1 ≤ a) (hd : d = m - millsL a) (hl : 0 ≤ d) (hu : d ≤ 0.53) :
    ∃ η : ℝ, 0 ≤ η ∧ η ≤ m*1.22+(2.4-3*m*d) ∧
      ∀ t : ℝ, a ≤ t → power10Small m t ≤
        m*(power10X a t)^3 + (2.4-3*m*d)*(power10X a t)^2 +
        (3*m*d^2-4.8*d)*power10X a t + (-m*d^3+2.4*d^2+1.675-power10Budget m d) +
        η*power10Extra a t := by
  obtain ⟨η,hη,hη',hs⟩ := power10_adjustment hm hm' ha hd hl hu
  refine ⟨η,hη,hη',?_⟩
  intro t ht
  have hp := hs t ht
  rw [hd] at hp ⊢
  rw [power10_small_expansion]
  unfold power10X
  linarith only [hp]

end Selection
