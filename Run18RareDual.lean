import Run18RareEnvelope
import Run18FloorRough

noncomputable section
open Real MeasureTheory
namespace Selection
variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {w t k : ℝ}

theorem rare18_dual (hp : Law p) (i : Fin n) (hw : 0 ≤ w) (ht : 0 < t)
    (hk : ∀ y, exp (t*(y-k)) ≤ w+rare18Tilt k y) :
    gaussianWidth p ≤ (1-p i)*(k+t) +
      exp (-t^2/2)*(w+(↑(n-1 : ℕ):ℝ)*exp (-k^2/2))/t := by
  obtain ⟨hi,he⟩ := rare18_cost i w t k
  have hx := (canonical_scores n).1 i
  have hh : Integrable (fun x => rare18B i w t k x/t) (gaussianSpace n) := hi.div_const t
  have hf : Integrable (fun x => x i+rare18B i w t k x/t) (gaussianSpace n) := hx.add hh
  have hu := mix18_major hp (fun j => if j = i then -0 else -(k+t)) hf
    (fun x j _ => rare18_envelope i j hw ht hk x)
  rw [barrier18_cost hp,integral_add hx hh,integral_div,
    gaussianMean (canonical_map n i),he] at hu
  linarith only [hu]

end Selection
