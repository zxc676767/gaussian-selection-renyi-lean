import Run18TwinMeanResult

/-! Theorem 182 for every positive order increment, with the indicator specializations for the exact numbers of decreases and increases. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}
variable {right : Bool} [NeZero n]
variable {g : ℝ → ℕ → ℕ → ℝ}

theorem twinstatistic18_result (ha : 1 < α) (p : ℕ → ℕ → Prop) [DecidableRel p] :
    (∫ h in Ioo 0 (log n), twinmean18F n α (fun _ i j => if p i j then 1 else 0) h) =
      (((twinjump18_finite (n:=n) ha).toFinset.filter fun u =>
        p (twinjump18J false n α u) (twinjump18J true n α u)).card : ℝ) := by
  rw [twinmean18_result ha]
  exact Finset.sum_boole _ _

theorem twinstatistic18_down (ha : 1 < α) :
    (∫ h in Ioo 0 (log n), twinmean18F n α (fun _ i j => if j < i then 1 else 0) h) =
      (((twinjump18_finite (n:=n) ha).toFinset.filter fun u =>
        twinjump18J true n α u < twinjump18J false n α u).card : ℝ) :=
  twinstatistic18_result ha (fun i j => j < i)

theorem twinstatistic18_up (ha : 1 < α) :
    (∫ h in Ioo 0 (log n), twinmean18F n α (fun _ i j => if i < j then 1 else 0) h) =
      (((twinjump18_finite (n:=n) ha).toFinset.filter fun u =>
        twinjump18J false n α u < twinjump18J true n α u).card : ℝ) :=
  twinstatistic18_result ha (fun i j => i < j)

theorem theorem182 (hb : 0 < b) (g : ℝ → ℕ → ℕ → ℝ) :
    IntegrableOn (twinmean18F n (1+b) g) (Ioo 0 (log n)) ∧
    (∫ h in Ioo 0 (log n), twinmean18F n (1+b) g h) =
      ∑ u ∈ (twinjump18_finite (n:=n) (lt_add_of_pos_right 1 hb)).toFinset,
        g u (twinjump18J false n (1+b) u) (twinjump18J true n (1+b) u) :=
  ⟨twinmean18_integrable (lt_add_of_pos_right 1 hb) g,
    twinmean18_result (lt_add_of_pos_right 1 hb) g⟩

end Selection
