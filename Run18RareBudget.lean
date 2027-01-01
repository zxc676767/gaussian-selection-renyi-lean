import Run18RareTilt
import Run18MixMajor
import Run18BarrierDirect

noncomputable section
open Real MeasureTheory ProbabilityTheory Finset
namespace Selection
variable {n : ℕ} {i j : Fin n} {w t k : ℝ}

def rare18B (i : Fin n) (w t k : ℝ) (x : Fin n → ℝ) :=
  w*rare18Tilt (-t) (x i) + ∑ j ∈ univ.erase i, rare18Tilt (-t) (x i)*rare18Tilt k (x j)

theorem rare18_cost (i : Fin n) (w t k : ℝ) :
    Integrable (rare18B i w t k) (gaussianSpace n) ∧
    (∫ x, rare18B i w t k x ∂gaussianSpace n) =
      exp (-t^2/2)*(w+(↑(n-1 : ℕ):ℝ)*exp (-k^2/2)) := by
  have h₀ := rare18_tilt i (-t)
  let f := fun (j : Fin n) (x : Fin n → ℝ) => rare18Tilt (-t) (x i)*rare18Tilt k (x j)
  have hi (j : Fin n) (hj : j ∈ univ.erase i) : Integrable (f j) (gaussianSpace n) :=
    (rare18_pair (mem_erase.mp hj).1.symm (-t) k).1
  have hc : Integrable (fun x => w*rare18Tilt (-t) (x i)) (gaussianSpace n) :=
    h₀.1.const_mul _
  have hs : Integrable (fun x => ∑ j ∈ univ.erase i, f j x) (gaussianSpace n) :=
    integrable_finset_sum _ hi
  refine ⟨hc.add hs,?_⟩
  have hv : (∑ j ∈ univ.erase i, ∫ x, f j x ∂gaussianSpace n) =
      ∑ _j ∈ univ.erase i, exp (-(-t)^2/2)*exp (-k^2/2) :=
    sum_congr rfl fun j hj => (rare18_pair (mem_erase.mp hj).1.symm (-t) k).2
  change (∫ x, w*rare18Tilt (-t) (x i) + ∑ j ∈ univ.erase i, f j x ∂gaussianSpace n) = _
  have hw := integral_smul (μ := gaussianSpace n) w (fun x => rare18Tilt (-t) (x i))
  simp only [smul_eq_mul] at hw
  rw [integral_add hc hs,hw,h₀.2,integral_finset_sum _ hi,hv,sum_const,
    card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul,neg_sq]
  ring

end Selection
