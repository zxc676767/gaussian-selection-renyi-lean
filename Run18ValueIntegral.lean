import Run18ValueTail
import Run18MixTangent

/-! Lower comparison of the maximum with one Gaussian and a constant. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Selection

variable {n : ℕ} [NeZero n]

theorem value18_price (i : Fin n) (a : Fin n → ℝ) (z : ℝ) :
    z + clip10U (z-a i) ≤ (∫ x, bin18Max a x ∂gaussianSpace n) +
      ∫ x, max (z-bin18Max a x) 0 ∂gaussianSpace n := by
  have hi := bin18_max_int a
  have hj : Integrable (fun x => max (z-bin18Max a x) 0) (gaussianSpace n) :=
    ((integrable_const z).sub hi).pos_part
  have hk : Integrable (fun x => max (x i-(z-a i)) 0) (gaussianSpace n) :=
    (((canonical_scores n).1 i).sub (integrable_const _)).pos_part
  have hc : Integrable (fun _ => z) (gaussianSpace n) := integrable_const _
  have hp : (fun x => z + max (x i-(z-a i)) 0) ≤
      (fun x => bin18Max a x + max (z-bin18Max a x) 0) := by
    intro x
    have hu : x i+a i ≤ bin18Max a x := le_topValue (fun j => x j+a j) i
    dsimp only
    rw [add_max]
    apply max_le
    · linarith only [hu,le_max_right (z-bin18Max a x) 0]
    linarith only [le_max_left (z-bin18Max a x) 0]
  have h := integral_mono (hc.add hk) (hi.add hj) hp
  simp only [Pi.add_apply,integral_add hc hk,integral_add hi hj,integral_const,
    measure_univ,ENNReal.one_toReal,one_smul,barrier18_one] at h
  exact h

theorem value18_basic (hn : 1 < n) (i : Fin n) (a : Fin n → ℝ) (v : ℝ)
    {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) :
    b*a i + (1-b)*(v+value18A i a) + bin18G b ≤
      (∫ x, bin18Max a x ∂gaussianSpace n) +
        1/((↑(n-1 : ℕ) : ℝ)*gaussianOmega v) := by
  obtain ⟨t,rfl⟩ := bin18_inverse hb
  let z := v + value18A i a
  have ht := (mix18_tangent t (z-a i)).1
  have he := (value18_price i a z).trans
    (add_le_add_left (value18_deficit_bound hn i a v) _)
  dsimp only [z] at ht he
  linarith only [ht,he]

end Selection
