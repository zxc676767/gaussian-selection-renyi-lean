import Gauss15Forms
import Ties15Tube

noncomputable section
open Complex Set
namespace Selection

def Gauss15Zone (a b : ℂ) : Prop :=
  |a.re| < 8 ∧ |b.re| < 8 ∧ |(b-a).re| < 8 ∧
  a.im^2+b.im^2+(b.im-a.im)^2 < 3*1.15^2

theorem gauss15_zone_scale {a b : ℂ} (h : Gauss15Zone a b)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : Gauss15Zone (a*s) (b*s) := by
  have hp (x : ℝ) (hx : |x| < 8) : |x*s| < 8 := by
    rw [abs_mul,_root_.abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_right (abs_nonneg x) hs.2).trans_lt hx
  have hu : s^2 ≤ 1 := by nlinarith [hs.1,hs.2]
  unfold Gauss15Zone
  rw [←sub_mul]
  simp only [mul_re,mul_im,ofReal_im,ofReal_re,mul_zero,sub_zero,zero_add]
  refine ⟨hp _ h.1,hp _ h.2.1,hp _ h.2.2.1,?_⟩
  rw [←sub_mul,mul_pow,mul_pow,mul_pow,←add_mul,←add_mul]
  exact (mul_le_of_le_one_right (by positivity) hu).trans_lt h.2.2.2

theorem gauss15_zones {p : Space15} (h : p ∈ tube15) :
    Gauss15Zone p.1 (p.1+p.2) ∧ Gauss15Zone (-p.1) p.2 ∧ Gauss15Zone (-(p.1+p.2)) (-p.2) := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  have h5 : p.1.im^2+p.2.im^2+(p.1.im+p.2.im)^2 < 3*1.15^2 := by
    nlinarith [sq_nonneg (p.1.im-p.2.im)]
  simp only [Gauss15Zone,add_sub_cancel_left,sub_neg_eq_add,neg_re,neg_im,add_re,add_im,
    abs_neg,sub_re,add_comm p.2 p.1] at h3 ⊢
  refine ⟨⟨h1,h3,h2,?_⟩,⟨h1,h2,h3,?_⟩,⟨h3,h2,?_,?_⟩⟩
  · linarith only [h5]
  · linarith only [h5]
  · rw [show -p.2.re+(p.1.re+p.2.re) = p.1.re by ring]
    exact h1
  · linarith only [h5]

def Gauss15Nonzero : Prop :=
  ∀ a b, Gauss15Zone a b → gauss15P a b ≠ 0

theorem gauss15_safe (h : Gauss15Nonzero) {a b : ℂ} (hz : Gauss15Zone a b) :
    Gauss15Safe a b :=
  fun _ ht => h _ _ (gauss15_zone_scale hz ht)

end Selection