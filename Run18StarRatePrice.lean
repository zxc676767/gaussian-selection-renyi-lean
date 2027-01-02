import Run18StarBoundResult

/-! A probability lower bound at the reference label bounds
every active price difference from below. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {i j k : Fin n} {t L : ℝ}

theorem star18_cdf (hi : i ≠ j) (z : ℝ) :
    (gaussianSpace n {x | x i - x j < √2*z}).toReal = gaussianPhi z := by
  have hm : Measurable (fun x : Fin n → ℝ => x i) := measurable_pi_apply i
  have hn : Measurable (fun x : Fin n → ℝ => x j) := measurable_pi_apply j
  have hi' := (canonical_indep n).indepFun hi
  have he := (indepFun_iff_map_prod_eq_prod_map_map hm.aemeasurable hn.aemeasurable).mp hi'
  rw [canonical_map,canonical_map] at he
  have hg : (gaussianSpace n).map (fun x => x i - x j) = gaussianReal 0 2 := by
    rw [←mix18_difference,←he,Measure.map_map (by fun_prop) (hm.prod_mk hn)]
    rfl
  have hu : (fun x : ℝ => √2*x) ⁻¹' Iio (√2*z) = Iio z := by
    ext x
    exact mul_lt_mul_left (show 0 < √(2:ℝ) by positivity)
  change ((gaussianSpace n) ((fun x => x i - x j) ⁻¹' Iio (√2*z))).toReal = _
  rw [←Measure.map_apply (hm.sub hn) measurableSet_Iio,hg,←mix18_scale,
    Measure.map_apply (by fun_prop) measurableSet_Iio,hu,gaussianPhi]

theorem star18_price [NeZero n] (hp : Law p) {c : Fin n → ℝ}
    (hc : pickMass (gaussianSpace n) (rule p (fun i x => x i) c) = p)
    (hi : i ∈ star18Set p j) {z : ℝ} (hz : gaussianPhi z ≤ p j) :
    √2*z ≤ c j - c i := by
  obtain ⟨r,hr⟩ := active_exists hp
  obtain ⟨hne,hp'⟩ := Finset.mem_erase.mp hi
  let d := (c j - c i) / √2
  have h2 : 0 < √(2:ℝ) := by positivity
  have hd : √2*d = c j - c i := mul_div_cancel₀ _ h2.ne'
  have hu : p j ≤ gaussianPhi d := by
    rw [←star18_cdf hne,hd]
    refine (congrFun hc j).symm.le.trans ?_
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [rule_wins (canonical_scores n).2.2 hr c] with x hx
    intro h
    change rule p (fun i x => x i) c x = j at h
    rw [h] at hx
    have he : x i + c i < x j + c j := hx.2 i (mem_positiveSupport.mp hp') hne
    exact show x i - x j < c j - c i by linarith only [he]
  exact (mul_le_mul_of_nonneg_left (gaussianPhi_strict.le_iff_le.mp (hz.trans hu))
    h2.le).trans_eq hd

end Selection
