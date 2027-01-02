import ThresholdLift
import Rank8Rate

/-! Dropping all other labels bounds a marginal. In particular the
probability of beating the leader is bounded by the total tail. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j : Fin n} {a h x u : ℝ}

theorem lowband18_cross (v : Fin n → ℝ) (hi : 0 < p i) (hj : 0 < p j)
    (hne : i ≠ j) (t : ℝ) :
    gaussianK p v t * gaussianOmega (t-v i) ≤ pairKernel (v i) (v j) t := by
  rw [← pairKernel_rest v hi hj hne]
  apply mul_le_of_le_one_right
  · exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPhi_pos _).le
  exact Finset.prod_le_one (fun _ _ => (gaussianPhi_pos _).le) (fun _ _ => gaussianPhi_le_one _)

theorem PriceSolution.lowband18_pair (hs : PriceSolution a h p v)
    (hi : 0 < p i) (hj : 0 < p j) (hne : i ≠ j) :
    gaussianPhi ((v j-v i)/√2) ≤ 1-p i := by
  have hu := integral_mono (gaussianJ_kernel_integrable hs.law v (v i))
    (pairKernel_integrable (v i) (v j)) (lowband18_cross v hi hj hne)
  rw [pairKernel_mass,pairWin_eq] at hu
  rw [hs.mass i hi,← neg_sub (v i) (v j),neg_div]
  change gaussianJ p v (v i) ≤ _ at hu
  linarith only [hu,triad_phi_add_neg ((v i-v j)/√2)]

theorem PriceSolution.lowband18_tail (hs : PriceSolution a h p v)
    (hi : 0 < p i) (hj : 0 < p j) (hne : i ≠ j)
    (ho : ∀ k, k ≠ i → p k ≤ p j) :
    gaussianPhi ((v j-v i)/√2) ≤ (↑(n-1 : ℕ):ℝ)*p j := by
  apply (hs.lowband18_pair hi hj hne).trans
  have he := Finset.sum_erase_add (s := Finset.univ) p (Finset.mem_univ i)
  rw [hs.law.2] at he
  have hu := Finset.sum_le_sum (s := Finset.univ.erase i)
    (fun k hk => ho k (Finset.mem_erase.mp hk).1)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin] at hu
  linarith only [hu,he]

end Selection
