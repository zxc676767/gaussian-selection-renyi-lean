import Triad11Raw

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {s u a b c t : ℝ}

theorem triad11_core_secant {F : ℝ → ℝ} (hc : ConvexOn ℝ univ F)
    (hb : ∀ t, |t| ≤ 1/4 → F t ≤ 1.32)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) 0.00033) (hu : 0.379 ≤ u)
    (hf : F v ≤ u) (hs : |s| ≤ 0.0003) : F s ≤ u+0.00252 := by
  obtain ⟨hs1,hs2⟩ := abs_le.mp hs
  rcases lt_trichotomy s v with h|h|h
  · have ht : -1/4 < s := by linarith only [hs1]
    have h0 := hc.slope_mono_adjacent (mem_univ _) (mem_univ _) ht h
    rw [div_le_div_iff₀ (sub_pos.mpr ht) (sub_pos.mpr h)] at h0
    have h1 : (1.32-u) ≤ 4*(v-(-1/4)) := by linarith only [hu,hv.1]
    apply le_of_mul_le_mul_right _ (sub_pos.mpr (ht.trans h))
    linarith only [h0,mul_le_mul_of_nonneg_right (hb (-1/4) (by norm_num [abs_le]))
      (sub_nonneg.mpr h.le),mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr ht.le),
      mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h.le),
      mul_le_mul_of_nonneg_right (show v-s ≤ 0.00063 by linarith only [hv.2,hs1])
        (sub_nonneg.mpr (ht.trans h).le)]
  · subst s
    linarith only [hf]
  have ht : s < 1/4 := by linarith only [hs2]
  have h0 := hc.slope_mono_adjacent (mem_univ _) (mem_univ _) h ht
  rw [div_le_div_iff₀ (sub_pos.mpr h) (sub_pos.mpr ht)] at h0
  have h1 : 1.32-u ≤ 4*(1/4-v) := by linarith only [hu,hv.2]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (h.trans ht))
  linarith only [h0,mul_le_mul_of_nonneg_right (hb (1/4) (by norm_num [abs_le]))
    (sub_nonneg.mpr h.le),mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr ht.le),
    mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h.le),
    mul_le_mul_of_nonneg_right (show s-v ≤ 0.00063 by linarith only [hv.1,hs2])
      (sub_nonneg.mpr (h.trans ht).le)]

theorem triad11_core_fifth (hz : a+b+c = 0) (hr : a^2+b^2+c^2 ≤ 0.000024)
    (hs : |s| ≤ 0.0003) :
    -triad11J5 (triad11Sym a b c) s ∈ Icc (0.1136:ℝ) 0.1421 := by
  have hs' : |s| ≤ 0.004 := hs.trans (by norm_num)
  obtain ⟨v,hv,hp,_⟩ := triad11_sample_F
  obtain ⟨bp,_,cp,_⟩ := triad11_control_F
  have h1 := triad11_core_secant cp bp hv (by norm_num : (0.379:ℝ) ≤ 0.628) hp hs
  have he : deriv sharp10E s ≤ -0.11368 := by
    let R := deriv sharp10E s+6*s*sharp10E s+(3+9*s^2)*sharp10D s
    change exp (3*s^2/2)*R ≤ 0.628+0.00252 at h1
    have h2 : R ≤ 0.63052 := by
      apply le_of_mul_le_mul_left _ (exp_pos (3*s^2/2))
      linarith only [(triad11_tiny_exp hs').1,h1]
    unfold R at h2
    linarith only [(triad11_local_center hs').1,h2]
  have hk := triad11_scale_bound hr
  have hp : 0 ≤ triad11Scale a b c := by linarith only [hk.1]
  have h5 := (triad11_centered_estimates hz (hs.trans (by norm_num))).2.2.2.2.2
  exact ⟨by linarith only [(abs_le.mp h5).2,hk.1,hk.2,mul_le_mul_of_nonneg_left he hp],
    (triad11_fifth_bounds hz hr hs').2⟩

set_option maxHeartbeats 1200000 in
theorem triad11_core_high (hz : a+b+c = 0) (hr : a^2+b^2+c^2 ≤ 0.000024)
    (ht : |t| ≤ 0.0003) :
    triad11U (triad11Sym a b c) t ∈ Icc (-0.0072:ℝ) (-0.0065) ∧
    triad11V (triad11Sym a b c) t ∈ Icc (-0.136:ℝ) (-0.1025) := by
  let J := triad11Sym a b c
  have hd4 (t : ℝ) : HasDerivAt (triad11J4 J) (triad11J5 J t) t :=
    (triad11_fifth triad11N ![a,b,c] t).2.differentiableAt.hasDerivAt
  have hd1 (t : ℝ) : HasDerivAt (deriv J) (deriv (deriv J) t) t :=
    (gaussianJ_twice triad11N ![a,b,c] t).hasDerivAt
  have hd0 (t : ℝ) : HasDerivAt J (deriv J t) t :=
    (gaussianJ_differentiable triad11N ![a,b,c] t).hasDerivAt
  have h : Triad11Seed J := triad11_seed hz hr
  obtain ⟨a0,a1,_,_,a4⟩ := h
  have ht' : |-t| ≤ 0.0003 := by rwa [abs_neg]
  have hb (z) (h : |z| ≤ 0.0003) : Triad11Spread J z :=
    triad11_spread hz hr (h.trans (by norm_num))
  have h4 : -triad11J4 J (-t) ∈ Icc (0.00573:ℝ) 0.00617 := by
    have hm (z) (h : |z| ≤ 0.0003) : |triad11J5 J z| ≤ 0.1421 :=
      abs_le.mpr ⟨by linarith only [(hb z h).2.2.2.2.2.2],by linarith only [(hb z h).2.2.2.2.2.1]⟩
    have hh := abs_le.mp (triad11_small_move hd4 ht' hm)
    constructor <;> linarith only [a4.1,a4.2,hh.1,hh.2]
  have h1 : deriv J (-t) ∈ Icc (0.42301:ℝ) 0.42327 := by
    have hm (z) (h : |z| ≤ 0.0003) : |deriv (deriv J) z| ≤ 0.41452 :=
      abs_le.mpr ⟨by linarith only [(hb z h).2.2.1.1],(hb z h).2.2.1.2⟩
    have hh := abs_le.mp (triad11_small_move hd1 ht' hm)
    constructor <;> linarith only [a1.1,a1.2,hh.1,hh.2]
  have h0 : J (-t) ∈ Icc (0.33320:ℝ) 0.33347 := by
    have hm (z) (h : |z| ≤ 0.0003) : |deriv J z| ≤ 0.42483 :=
      abs_le.mpr ⟨by linarith only [(hb z h).2.1.1],(hb z h).2.1.2⟩
    have hh := abs_le.mp (triad11_small_move hd0 ht' hm)
    constructor <;> linarith only [a0.1,a0.2,hh.1,hh.2]
  have hu := triad11_ratio (k := 3) (l := 0.0065) (r := 0.0072)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h0 h1 h4 (by norm_num) (by norm_num)
  have h5 : -triad11J5 J (-t) ∈ Icc (0.1136:ℝ) 0.1421 := triad11_core_fifth hz hr ht'
  have hv := triad11_ratio (k := 4) (l := 0.1025) (r := 0.136)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h0 h1 h5 (by norm_num) (by norm_num)
  rw [neg_mul,neg_div] at hu hv
  change triad11U J t ∈ _ ∧ triad11V J t ∈ _
  unfold triad11U triad11V triad11Jet
  exact ⟨⟨by linarith only [hu.2],by linarith only [hu.1]⟩,
    ⟨by linarith only [hv.2],by linarith only [hv.1]⟩⟩

end Selection
