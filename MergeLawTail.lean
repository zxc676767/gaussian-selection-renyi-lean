import MergeLawSign
import MergeLawWeight
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Distribution-function form of the stop-loss transform and of the binary
hypothesis. Integrability follows from the mean normalization. -/
noncomputable section
open Real Set MeasureTheory Filter
namespace MergeLaw

def stop (G : ℝ → ℝ) (z : ℝ) := ∫ t in Ioi z, 1-G t

def binary (F : ℝ → ℝ) (a : ℝ) := stop (scaled F a * scaled F 1) 0

structure Law (F : ℝ → ℝ) : Prop where
  mono : Monotone F
  nonneg : ∀ t, 0 ≤ F t
  le : ∀ t, F t ≤ 1
  interior : ∀ t, 0 < t → 0 < F t ∧ F t < 1
  mean : stop F 0 = 1

structure Admissible (G : ℝ → ℝ) : Prop where
  mono : Monotone G
  nonneg : ∀ t, 0 ≤ G t
  le : ∀ t, G t ≤ 1
  pos : ∀ t, 0 < t → 0 < G t
  finite : IntegrableOn (fun t => 1-G t) (Ioi 0)

variable {F G W : ℝ → ℝ} {σ p c d z : ℝ}

theorem admissible_one : Admissible 1 := by
  refine ⟨fun _ _ _ => le_rfl,fun _ => zero_le_one,fun _ => le_rfl,fun _ _ => zero_lt_one,?_⟩
  simp only [Pi.one_apply,sub_self,IntegrableOn]
  exact integrable_zero _ _ _

theorem Admissible.mul (h : Admissible G) (k : Admissible W) : Admissible (G * W) := by
  have hu (t : ℝ) : (G * W) t ≤ 1 :=
    (mul_le_of_le_one_right (h.nonneg _) (k.le _)).trans (h.le _)
  have hm : Monotone (G * W) :=
    fun x y hxy => mul_le_mul (h.mono hxy) (k.mono hxy) (k.nonneg x) (h.nonneg y)
  refine ⟨hm,fun t => mul_nonneg (h.nonneg t) (k.nonneg t),hu,
    fun t ht => mul_pos (h.pos t ht) (k.pos t ht),?_⟩
  apply Integrable.mono' (h.finite.add k.finite)
    (measurable_const.sub hm.measurable).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hu _))]
  simp only [Pi.mul_apply,Pi.add_apply]
  linarith only [mul_nonneg (sub_nonneg.mpr (h.le t)) (sub_nonneg.mpr (k.le t))]

theorem stop_dilation (G : ℝ → ℝ) (hd : 0 < d) :
    stop (fun t => G (t/d)) 0 = d * stop G 0 := by
  simpa only [stop,div_eq_mul_inv,zero_mul,inv_inv,smul_eq_mul] using
    integral_comp_mul_right_Ioi (fun u => 1-G u) 0 (inv_pos.mpr hd)

theorem stop_scaled (h : Law F) (hc : 0 < c) : stop (scaled F c) 0 = c := by
  rw [show scaled F c = fun t => F (t/c) by ext t; simp [scaled,hc.ne'],
    stop_dilation _ hc,h.mean,mul_one]

theorem scaled_zero (F : ℝ → ℝ) : scaled F 0 = 1 := by ext; simp [scaled]

theorem Law.scaled_admissible (h : Law F) (hc : 0 ≤ c) : Admissible (scaled F c) := by
  rcases hc.eq_or_lt with rfl|hc
  · rw [scaled_zero]; exact admissible_one
  have he (t : ℝ) : scaled F c t = F (t/c) := if_neg hc.ne'
  constructor
  · intro a b hab
    rw [he,he]
    exact h.mono (div_le_div_of_nonneg_right hab hc.le)
  · intro t; rw [he]; exact h.nonneg _
  · intro t; rw [he]; exact h.le _
  · intro t ht; rw [he]; exact (h.interior _ (div_pos ht hc)).1
  exact Integrable.of_integral_ne_zero (show stop (scaled F c) 0 ≠ 0 by
    rw [stop_scaled h hc]; exact hc.ne')

theorem radius_dilation (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) :
    d * radius p (c/d) 1 = radius p c d := by
  have hu := div_pos hc hd
  have hv := zero_lt_one.trans (radius_gt hp hu zero_lt_one).2
  have hv' := hc.trans (radius_gt hp hc hd).1
  apply Real.rpow_left_injOn hp.ne' (mul_nonneg hd.le hv.le) hv'.le
  change (d * radius p (c/d) 1) ^ p = radius p c d ^ p
  rw [Real.mul_rpow hd.le hv.le,radius_pow hp hc.le hd.le,
    radius_pow hp hu.le zero_le_one,Real.div_rpow hc.le hd.le,Real.one_rpow,
    mul_add,mul_div_cancel₀ _ (rpow_pos_of_pos hd p).ne',mul_one]

theorem stop_pair (F : ℝ → ℝ) (hc : 0 < c) (hd : 0 < d) :
    stop (scaled F c * scaled F d) 0 = d * binary F (c/d) := by
  unfold binary
  rw [← stop_dilation _ hd]
  congr 1
  ext t
  simp only [Pi.mul_apply,scaled,if_neg hc.ne',if_neg hd.ne',
    if_neg (div_pos hc hd).ne',if_neg one_ne_zero,div_one]
  rw [div_div_div_cancel_right₀ hd.ne']

theorem tail_difference (hG : Admissible G) (hW : Admissible W) (hz : 0 ≤ z) (σ : ℝ) :
    σ*(stop G z-stop W z) = ∫ t in Ioi z, σ*(W t-G t) := by
  unfold stop
  rw [← integral_sub (hG.finite.mono_set (Ioi_subset_Ioi hz))
    (hW.finite.mono_set (Ioi_subset_Ioi hz)),← integral_mul_left]
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

theorem merge_pair (h : Law F) (hσ : σ = 1 ∨ σ = -1)
    (hf : ConcaveOn ℝ univ (profile F σ)) (hp : 0 < p)
    (ha : ∀ a, 0 ≤ a → 0 ≤ σ*(radius p a 1 - binary F a))
    (hW : Admissible W) (hc : 0 < c) (hd : 0 < d) (hz : 0 ≤ z) :
    0 ≤ σ*(stop (W * scaled F (radius p c d)) z - stop (W * (scaled F c * scaled F d)) z) ∧
    (StrictConcaveOn ℝ univ (profile F σ) → 0 < z →
      0 < σ*(stop (W * scaled F (radius p c d)) z - stop (W * (scaled F c * scaled F d)) z)) := by
  have hr := hc.trans (radius_gt hp hc hd).1
  have hr' := h.scaled_admissible hr.le
  have he := (h.scaled_admissible hc.le).mul (h.scaled_admissible hd.le)
  have hi : IntegrableOn (gap F σ c d (radius p c d)) (Ioi 0) := by
    unfold IntegrableOn
    convert Integrable.const_mul (hr'.finite.sub he.finite) σ using 1
    ext t
    simp only [gap,Pi.mul_apply,Pi.sub_apply]
    ring
  have hm : 0 ≤ ∫ t in Ioi 0, gap F σ c d (radius p c d) t := by
    change 0 ≤ ∫ t in Ioi 0, σ*((scaled F c * scaled F d) t - scaled F (radius p c d) t)
    rw [← tail_difference hr' he le_rfl,stop_pair F hc hd,stop_scaled h hr,
      ← radius_dilation hp hc hd,← mul_sub,mul_left_comm]
    exact mul_nonneg hd.le (ha _ (div_pos hc hd).le)
  have hcros := weighted_crossing (P := StrictConcaveOn ℝ univ (profile F σ))
    hz hW.mono hW.nonneg hW.le hW.pos hi hm
    (fun _ _ hx hxy => gap_cross h.interior hσ hf hp hc hd hx hxy)
  have hsame : σ*(stop (W * scaled F (radius p c d)) z - stop (W * (scaled F c * scaled F d)) z) =
      ∫ t in Ioi z, W t * gap F σ c d (radius p c d) t := by
    rw [tail_difference (hW.mul hr') (hW.mul he) hz]
    apply integral_congr_ae
    filter_upwards with t
    simp only [gap,Pi.mul_apply]
    ring
  rw [hsame]
  exact hcros

end MergeLaw
