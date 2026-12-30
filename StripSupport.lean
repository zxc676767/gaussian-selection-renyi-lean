import StripRatio
import ZoneOuter

/-! Uniform bounds on the strip and the two analytic supporting factors. -/
noncomputable section
open Set
namespace Selection

theorem strip_mills_bound {x b : ℝ} (hb : 0 ≤ b) (hx : x ≤ b) : millsL x ≤ b+1 := by
  have h0 := zoneQ_mills_zero
  have h1 := gaussianOmega_strictAnti.antitone hb
  apply (millsL_strict.monotone hx).trans
  unfold millsL at h0 ⊢
  linarith

theorem strip_omega_bound {x b : ℝ} (hb : 0 ≤ b) (hx : -b ≤ x) : gaussianOmega x ≤ b+1 := by
  have h0 := strip_mills_bound (b := 0) le_rfl (neg_nonpos.mpr hb)
  unfold millsL at h0
  exact (gaussianOmega_strictAnti.antitone hx).trans (by linarith)

theorem strip_product {z : ℂ} (hz : |z.im| ≤ 1.26) : ‖stripL z * stripOmega z‖ ≤ 25 := by
  have he := strip_ratio_bound hz
  have hp := millsV_pos z.re
  unfold millsV at hp
  rw [norm_mul]
  refine (mul_le_mul he.2 he.1 (norm_nonneg _) ((norm_nonneg _).trans he.2)).trans ?_
  linarith

theorem strip_Q_bound {z : ℂ} (hz : |z.im| ≤ 1.26) :
    ‖stripQ z‖ ≤ ‖stripL z‖^2 + 26 := by
  rw [stripQ]
  refine (norm_sub_le _ _).trans (add_le_add (norm_pow _ _).le ?_)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  linarith [strip_product hz]

theorem strip_raw_bound {z : ℂ} (hz : |z.im| ≤ 1.26) (hx : |z.re| ≤ 25) :
    ‖stripOmega z‖ ≤ 10^4 ∧ ‖stripOmega z * stripL z‖ ≤ 10^4 ∧
    ‖stripOmega z * stripQ z‖ ≤ 10^4 := by
  obtain ⟨h1,h2⟩ := strip_ratio_bound hz
  have hl : ‖stripL z‖ ≤ 130 := by
    linarith [strip_mills_bound (by norm_num) (abs_le.mp hx).2]
  have hw : ‖stripOmega z‖ ≤ 130 := by
    linarith [strip_omega_bound (by norm_num) (abs_le.mp hx).1]
  have h := strip_product hz
  rw [mul_comm] at h
  refine ⟨by linarith,by linarith,?_⟩
  rw [norm_mul]
  rw [norm_mul] at h
  refine (mul_le_mul_of_nonneg_left (strip_Q_bound hz) (norm_nonneg _)).trans ?_
  nlinarith only [hw,mul_le_mul h hl (norm_nonneg _) (by norm_num)]

theorem strip_support {a : ℝ} (ha : a ≤ 3) {z : ℂ} (hz : ringRect (-3) 3 (3/2) z) :
    DifferentiableAt ℂ stripL (a-z) ∧ DifferentiableAt ℂ stripQ (a-z) ∧
    ‖stripL (a-z)‖ ≤ 40 ∧ ‖stripQ (a-z)‖ ≤ 2000 := by
  obtain ⟨he,hi⟩ := zone_outer_rect hz
  have h : |((a:ℂ)-z).im| ≤ 1.26 := by
    rw [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg]
    linarith
  have hm : ((a:ℂ)-z).re ≤ 7 := by simp only [Complex.sub_re,Complex.ofReal_re];linarith [(abs_le.mp he).1]
  have hd := strip_ratio_diff h
  have hh : ‖stripL (a-z)‖ ≤ 40 := by
    linarith only [(strip_ratio_bound h).2,strip_mills_bound (by norm_num) hm]
  exact ⟨hd.2.1,hd.2.2,hh,by nlinarith [strip_Q_bound h,norm_nonneg (stripL (a-z))]⟩

theorem strip_support_hol {a : ℝ} (ha : a ≤ 3) :
    ZoneHol (fun y => millsL (a-y)) 40 ∧ ZoneHol (fun y => millsQ (a-y)) 2000 := by
  have hd (z : ℂ) : DifferentiableAt ℂ (fun w : ℂ => (a:ℂ)-w) z :=
    (differentiableAt_const _).sub differentiableAt_id
  constructor
  · refine ⟨fun z => stripL (a-z),fun z hz =>
      ⟨(strip_support ha hz).1.comp z (hd z),(strip_support ha hz).2.2.1⟩,?_⟩
    intro t _
    simp only [← Complex.ofReal_sub,strip_L_real]
  refine ⟨fun z => stripQ (a-z),fun z hz =>
    ⟨(strip_support ha hz).2.1.comp z (hd z),(strip_support ha hz).2.2.2⟩,?_⟩
  intro t _
  simp only [← Complex.ofReal_sub,strip_Q_real]

theorem strip_cut_hol {a : Option ℝ} (ha : ∀ u ∈ a, u ≤ 3) :
    ZoneHol (zoneCutU a) 40 ∧ ZoneHol (fun y => momentZoneQ (zoneCutU a y)) 2000 := by
  cases a with
  | some u =>
    simp only [zoneCutU,momentZoneQ_mills]
    exact strip_support_hol (ha u rfl)
  | none =>
    simp only [zoneCutU,momentZoneQ,if_true]
    constructor
    · exact ⟨fun _ => 0,fun _ _ => ⟨differentiableAt_const _,by norm_num⟩,by simp [zoneCutU]⟩
    · exact ⟨fun _ => 0,fun _ _ => ⟨differentiableAt_const _,by norm_num⟩,by simp [zoneCutU]⟩

end Selection
