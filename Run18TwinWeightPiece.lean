import Run18TwinGapResult

/-! A jump contributes its prescribed value once on the interval ending at the next change. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}
variable {right : Bool} [NeZero n]
variable {g : ℝ → ℕ → ℕ → ℝ}

def twinweight18Piece (n : ℕ) (α : ℝ) (g : ℝ → ℕ → ℕ → ℝ) (u : ℝ) :=
  (Ioo u (twingap18V n α u)).indicator (fun _ =>
    g u (twinjump18J false n α u) (twinjump18J true n α u) / (twingap18V n α u - u))

omit [NeZero n] in
theorem twinweight18_integrable (n : ℕ) (α : ℝ) (g : ℝ → ℕ → ℕ → ℝ) (u : ℝ) :
    Integrable (twinweight18Piece n α g u) := by
  rw [twinweight18Piece,integrable_indicator_iff measurableSet_Ioo]
  exact integrableOn_const.mpr (Or.inr measure_Ioo_lt_top)

theorem twinweight18_piece (ha : 1 < α) (hu : u ∈ twinjump18E n α) (g : ℝ → ℕ → ℕ → ℝ) :
    ∫ h, twinweight18Piece n α g u h =
      g u (twinjump18J false n α u) (twinjump18J true n α u) := by
  have hp := sub_pos.mpr (twingap18_next ha (Or.inr hu) hu.1.2).sep
  rw [twinweight18Piece,integral_indicator_const _ measurableSet_Ioo,smul_eq_mul,
    Real.volume_Ioo,ENNReal.toReal_ofReal hp.le,mul_div_cancel₀ _ hp.ne']

theorem twinweight18_sum (ha : 1 < α) (g : ℝ → ℕ → ℕ → ℝ) :
    (∫ h, ∑ u ∈ (twinjump18_finite (n:=n) ha).toFinset, twinweight18Piece n α g u h) =
      ∑ u ∈ (twinjump18_finite (n:=n) ha).toFinset,
        g u (twinjump18J false n α u) (twinjump18J true n α u) := by
  rw [integral_finset_sum _ (fun u _ => twinweight18_integrable n α g u)]
  apply Finset.sum_congr rfl
  intro u hu
  exact twinweight18_piece ha ((twinjump18_finite (n:=n) ha).mem_toFinset.mp hu) g

end Selection
