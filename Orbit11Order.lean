import Orbit11Shape
import Orbit11Shift

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory ProbabilityTheory
variable {k l m : ℕ} {u d e α : ℝ}

theorem orbit11_integral_lt {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (h : ∀ t, f t < g t) : (∫ t, f t) < ∫ t, g t := by
  apply lt_of_le_of_ne (integral_mono hf hg (fun x => (h x).le))
  intro he
  obtain ⟨t,ht⟩ := ((integral_eq_zero_iff_of_nonneg
    (fun t => sub_nonneg.mpr (h t).le) (hg.sub hf)).mp
      (by rw [integral_sub hg hf,he,sub_self])).exists
  exact (sub_pos.mpr (h t)).ne' ht

namespace Orbit11Shape
variable (h : Orbit11Shape k l m u)
include h

theorem first_strict : StrictMono (orbit11A k l m u) := by
  intro d e hd
  apply orbit11_integral_lt (h.kernel_int d 0) (h.kernel_int e 0)
  intro t
  have hb := pow_le_pow_left₀ (gaussianPhi_pos _).le
    (gaussianPhi_mono (add_le_add_left (mul_le_mul_of_nonneg_left hd.le h.middle.le) t)) l
  have hc := pow_lt_pow_left₀ (gaussianPhi_strict (add_lt_add_left hd t))
    (gaussianPhi_pos _).le h.right.ne'
  apply mul_lt_mul_of_pos_right _ (gaussianOmega_pos _)
  exact (mul_lt_mul_of_pos_left hc
    (mul_pos (pow_pos (gaussianPhi_pos _) _) (pow_pos (gaussianPhi_pos _) _))).trans_le
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (pow_nonneg (gaussianPhi_pos _).le _))
      (pow_nonneg (gaussianPhi_pos _).le _))

theorem last_strict : StrictAntiOn (orbit11C k l m u) (Ici 0) := by
  intro d hd e he hde
  have h₁ (w : ℝ) : orbit11C k l m u w = ∫ t, orbit11F k l m u 1 w t := by
    simpa only [orbit11C,one_mul] using orbit11F_integral k l m u 1 w
  rw [h₁,h₁]
  apply orbit11_integral_lt (orbit11F_int h.left l m u zero_le_one he)
    (orbit11F_int h.left l m u zero_le_one hd)
  intro t
  simp only [orbit11F,orbit11D,one_mul,sub_add_cancel]
  have hi := mul_lt_mul_of_pos_left hde (sub_pos.mpr h.bound)
  have ha := pow_lt_pow_left₀ (gaussianPhi_strict (sub_lt_sub_left hde t))
    (gaussianPhi_pos _).le h.left.ne'
  have hb := pow_le_pow_left₀ (gaussianPhi_pos _).le
    (gaussianPhi_mono (show t-e+u*e ≤ t-d+u*d by linarith only [hi])) l
  refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ?_ (pow_pos (gaussianPhi_pos _) _))
    (gaussianOmega_pos _)
  exact (mul_lt_mul_of_pos_right ha (pow_pos (gaussianPhi_pos _) _)).trans_le
    (mul_le_mul_of_nonneg_left hb (pow_nonneg (gaussianPhi_pos _).le _))

theorem cont_first : ContinuousOn (orbit11A k l m u) (Ici 0) := by
  simpa only [orbit11A,zero_mul,neg_zero] using orbit11J_cont h.left l m u le_rfl

theorem cont_second : ContinuousOn (orbit11B k l m u) (Ici 0) :=
  orbit11J_cont h.left l m u h.middle.le

theorem cont_last : ContinuousOn (orbit11C k l m u) (Ici 0) := by
  simpa only [orbit11C,one_mul] using orbit11J_cont h.left l m u zero_le_one

theorem limit_second : Tendsto (orbit11B k l m u) atTop (𝓝 0) :=
  orbit11J_limit h.left l m u h.middle

theorem limit_last : Tendsto (orbit11C k l m u) atTop (𝓝 0) := by
  simpa only [orbit11C,one_mul] using orbit11J_limit h.left l m u zero_lt_one

theorem limit_first : Tendsto (orbit11A k l m u) atTop (𝓝 (1/k)) := by
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr h.left
  have he : orbit11A k l m u = fun d =>
      (1 - l * orbit11B k l m u d - m * orbit11C k l m u d)/k := by
    ext d
    rw [eq_div_iff hk.ne']
    linarith only [h.total d]
  rw [he]
  simpa using ((tendsto_const_nhds (x := (1 : ℝ)) |>.sub
    (h.limit_second.const_mul (l : ℝ))).sub (h.limit_last.const_mul (m : ℝ))).div_const (k : ℝ)

end Orbit11Shape

end Selection
