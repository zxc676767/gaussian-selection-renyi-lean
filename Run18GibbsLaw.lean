import GaussianExtrema

/-! Smooth approximation to the maximum and its probability vector. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ}

def gibbs18Z (x : Fin n → ℝ) := ∑ i, exp (x i)
def gibbs18W (x : Fin n → ℝ) (i : Fin n) := exp (x i) / gibbs18Z x
def gibbs18F (x : Fin n → ℝ) := log (gibbs18Z x)
def gibbs18Mean (x v : Fin n → ℝ) := ∑ i, gibbs18W x i * v i

variable [NeZero n]

theorem gibbs18_pos (x : Fin n → ℝ) : 0 < gibbs18Z x :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

theorem gibbs18_law (x : Fin n → ℝ) : Law (gibbs18W x) := by
  refine ⟨fun i => div_nonneg (exp_pos _).le (gibbs18_pos x).le,?_⟩
  unfold gibbs18W
  rw [← Finset.sum_div]
  exact div_self (gibbs18_pos x).ne'

theorem gibbs18_unit (x : Fin n → ℝ) (i : Fin n) : |gibbs18W x i| ≤ 1 := by
  rw [abs_of_nonneg ((gibbs18_law x).1 i)]
  exact law_le_one (gibbs18_law x) i

theorem gibbs18_mean (x v : Fin n → ℝ) :
    |gibbs18Mean x v| ≤ ∑ i, |v i| := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (gibbs18_unit _ _)

theorem gibbs18_window (x : Fin n → ℝ) :
    topValue x ≤ gibbs18F x ∧ gibbs18F x ≤ topValue x + log n := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  constructor
  · obtain ⟨i,hi⟩ := topValue_attained x
    rw [← hi,gibbs18F,le_log_iff_exp_le (gibbs18_pos _)]
    exact Finset.single_le_sum (f := fun j => exp (x j))
      (fun _ _ => (exp_pos _).le) (Finset.mem_univ i)
  rw [gibbs18F,log_le_iff_le_exp (gibbs18_pos _),exp_add,exp_log hn,mul_comm]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    exp_le_exp.mpr (le_topValue x i)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h

end Selection
