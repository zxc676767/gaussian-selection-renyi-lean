import Run18MixTangent
import Run18MixJoint
import Run18MixVertex

/-! The dual lower bound for two active labels holds for every price
vector, including arbitrary prices on unused labels. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory
namespace Selection

variable {n : ℕ} [NeZero n] {i j : Fin n} {b : ℝ}

omit [NeZero n] in
theorem mix18_two_int (hij : i ≠ j) (t : ℝ) :
    (∫ x, max (x i - x j - t) 0 ∂gaussianSpace n) =
    ∫ v, max (v.1-v.2-t) 0 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let f : ℝ × ℝ → ℝ := fun v => max (v.1-v.2-t) 0
  have hf : Measurable f := by unfold f;fun_prop
  have hi := (canonical_indep n).indepFun hij
  have hm : Measurable (fun x : Fin n → ℝ => x i) := measurable_pi_apply i
  have hn : Measurable (fun x : Fin n → ℝ => x j) := measurable_pi_apply j
  have he := (indepFun_iff_map_prod_eq_prod_map_map hm.aemeasurable hn.aemeasurable).mp hi
  rw [canonical_map,canonical_map] at he
  change (∫ x, f (x i,x j) ∂gaussianSpace n) = _
  rw [←integral_map (hm.prod_mk hn).aemeasurable hf.aestronglyMeasurable,he]

theorem mix18_two_price (i j : Fin n) (d : Fin n → ℝ) :
    (d j + (∫ x, max (x i - x j - (d j - d i)) 0 ∂gaussianSpace n)) ≤
      surplus (gaussianSpace n) (fun i x => x i) d := by
  obtain ⟨hz,hc,_⟩ := canonical_scores n
  have ha : Integrable (fun x => x j + d j) (gaussianSpace n) :=
    (hz j).add (integrable_const _)
  have hb : Integrable (fun x => max (x i - x j - (d j-d i)) 0) (gaussianSpace n) :=
    (((hz i).sub (hz j)).sub (integrable_const _)).pos_part
  have he : (∫ x, x j + d j ∂gaussianSpace n) = d j := by
    rw [integral_add (hz j) (integrable_const _),hc j,integral_const]
    simp
  have hu := integral_mono (ha.add hb) (topIntegrable hz d) (by
    intro x
    rw [Pi.add_apply]
    apply add_le_of_le_sub_left
    apply max_le
    · linarith only [le_topValue (fun k => x k+d k) i]
    exact sub_nonneg.mpr (le_topValue (fun k => x k+d k) j))
  simp only [Pi.add_apply] at hu
  rw [integral_add ha hb,he] at hu
  exact hu

theorem mix18_two_lower (hij : i ≠ j) (hb : b ∈ Ioo (0:ℝ) 1) :
    √2 * bin18G b ≤ gaussianWidth (mix18P b (Pi.single i 1) (Pi.single j 1)) := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨d,rfl⟩
  have hv := mix18_minor hb (d j-d i)
  rw [←mix18_two_int hij] at hv
  have ht := mix18_two_price i j d
  rw [cost,mix18_split]
  have he (k : Fin n) : ∑ u, (Pi.single k (1:ℝ) : Fin n → ℝ) u * d u = d k := by
    simp [Pi.single_apply]
  rw [he,he]
  change _ ≤ surplus (gaussianSpace n) (fun i x => x i) d - _
  linarith only [ht,hv]

end Selection
