import Triad11Pair

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {F D E : ℝ → ℝ} {B s : ℝ}

theorem Triad11Pair.small (h : Triad11Pair F B) (hs : |s| ≤ 1/2) :
    triad11Weighted F s ∈ Icc 0 (1.6*B) := by
  have h1 : exp (3*s^2/2) ≤ 1.6 := by
    apply le_of_mul_le_mul_right _ (exp_pos (-(3*s^2/2)))
    rw [← exp_add,add_neg_cancel,exp_zero]
    have h2 := pow_le_pow_left₀ (abs_nonneg s) hs 2
    rw [sq_abs] at h2
    linarith only [h2,add_one_le_exp (-(3*s^2/2))]
  exact ⟨mul_nonneg (exp_pos _).le (h.val s).1,mul_le_mul h1 (h.val s).2 (h.val s).1 (by norm_num)⟩

set_option maxHeartbeats 600000 in
theorem Triad11Pair.errors (h : Triad11Pair F B)
    (hd : ∀ t, HasDerivAt F (D t) t) (he : ∀ t, HasDerivAt D (E t) t)
    (hs : |s| ≤ 0.02) : |D s| ≤ 4*B ∧ |E s| ≤ 4*B := by
  have hh : Triad11Mix (triad11Weighted F) := h.1
  let d := triad11Linear F D s
  have hb := (h.val s).1.trans (h.val s).2
  have hl := (h.small (show |(-1/2:ℝ)| ≤ 1/2 by norm_num [abs_le])).2
  have hr := (h.small (show |(1/2:ℝ)| ≤ 1/2 by norm_num [abs_le])).2
  have hm := (h.small (hs.trans (by norm_num))).1
  have hx := abs_le.mp hs
  have h1 : -1/2 < s := by linarith only [hx.1]
  have h2 : s < 1/2 := by linarith only [hx.2]
  have h3 := hh.convex.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) h2
    (triad11_weighted_first hd s)
  have h4 := hh.convex.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) h1
    (triad11_weighted_first hd s)
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h2)] at h3
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h1)] at h4
  have h5 : d ≤ 3.5*B := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr h2)
    unfold d
    linarith only [hr,hm,h3,hb,mul_le_mul_of_nonneg_right hx.2 hb]
  have h6 : -(3.5*B) ≤ d := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr h1)
    unfold d
    linarith only [hl,hm,h4,hb,mul_le_mul_of_nonneg_right hx.1 hb]
  have h7 : |D s+3*s*F s| ≤ 3.5*B := by
    apply le_trans _ (abs_le.mpr ⟨h6,h5⟩)
    unfold d triad11Linear
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_exp_iff.mpr (by positivity))
  have hd' : |D s| ≤ 4*B := by
    have h8 := mul_le_mul hs (h.val s).2 (h.val s).1 (by norm_num)
    rw [← abs_of_nonneg (h.val s).1,← abs_mul] at h8
    rw [abs_le]
    constructor <;> linarith only [hb,(abs_le.mp h7).1,(abs_le.mp h7).2,(abs_le.mp h8).1,(abs_le.mp h8).2]
  refine ⟨hd',?_⟩
  have h9 := mul_le_mul hs hd' (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h9
  have h10 := pow_le_pow_left₀ (abs_nonneg s) hs 2
  rw [sq_abs] at h10
  have h11 := mul_le_mul_of_nonneg_right h10 hb
  have h12 := mul_le_mul_of_nonneg_left (h.val s).2 (sq_nonneg s)
  have h13 := mul_nonneg (sq_nonneg s) (h.val s).1
  obtain ⟨h14,h15⟩ := h.second hd he s
  rw [abs_le]
  constructor <;> linarith only [hb,h11,h12,h13,h14,h15,(h.val s).1,(h.val s).2,
    (abs_le.mp h9).1,(abs_le.mp h9).2]

end Selection
