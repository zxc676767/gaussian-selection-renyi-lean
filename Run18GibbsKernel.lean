import Run18GibbsDiff

/-! Continuous bounded derivative of the weights in any fixed direction. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ}

def gibbs18H (x v : Fin n → ℝ) (i : Fin n) :=
  gibbs18W x i * (v i-gibbs18Mean x v)

variable [NeZero n]

theorem gibbs18_H (v : Fin n → ℝ) (i : Fin n) : Continuous (fun x => gibbs18H x v i) :=
  (gibbs18_W i).mul (continuous_const.sub (gibbs18_M v))

theorem gibbs18_bdd (x v : Fin n → ℝ) (i : Fin n) :
    |gibbs18H x v i| ≤ 2 * ∑ j, |v j| := by
  have ht : |v i| ≤ ∑ j, |v j| := Finset.single_le_sum
    (f := fun j => |v j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  rw [gibbs18H,abs_mul,two_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (gibbs18_unit x i)).trans
    ((abs_sub _ _).trans (add_le_add ht (gibbs18_mean x v)))

theorem gibbs18_derive {x : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {t c : ℝ}
    (hh : ∀ i, HasDerivAt (fun s => x s i) (c*v i) t) (i : Fin n) :
    HasDerivAt (fun s => gibbs18W (x s) i) (c*gibbs18H (x t) v i) t := by
  have he : gibbs18Mean (x t) (fun j => c*v j) = c*gibbs18Mean (x t) v := by
    simp only [gibbs18Mean,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have h := gibbs18_weight (v := fun j => c*v j) hh i
  rw [he] at h
  convert h using 1
  unfold gibbs18H
  ring

end Selection
