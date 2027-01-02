import Run18MassListBlock

/-! On each nonuniform right row, both the displayed distribution and cost agree with the exact constrained optimizer candidates. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory ProbabilityTheory
variable {x y a b : ℝ} {f w : ℝ → ℝ}
variable {r j : ℕ} {p : Fin n → ℝ}

theorem masslist18_right (ha : 1 < α) (hm : 0 < m) (hh : 0 < h)
    (hu : h < log (1+(m:ℝ))) (hn : 1+0+m ≤ n) :
    masslist18P n true m α h = orbit11Point α h (1/2) hn ∧
      masslist18C true m α h = orbit11Track 1 0 m α h (1/2) ∧
      IntegrableOn (masscost18L (masscost18F m) (masslist18M true m α h)) (Ioi 0) := by
  obtain ⟨d,hd,rfl⟩ := twininverse18_exists zero_lt_one hm ha (h:=h)
    (by simpa only [Nat.cast_one,log_one] using
      (show h ∈ Ioo 0 (log (1+(m:ℝ))) from ⟨hh,hu⟩))
  have he : masslist18M true m α (twinlevel18H 1 m α d) = masscost18F m d :=
    masscut18_nonneg ha hm hd.le
  have hw := masscost18_result hm d
  refine ⟨?_,?_,by rw [he]; exact hw.1⟩
  · simp only [masslist18P,he,if_true,orbit11Point,if_neg hm.ne',
      orbit11_direct_scale (twinlevel18_shape zero_lt_one hm) ha
        (twinlevel18_scale zero_lt_one hm ha hd),masslist18_ray,masslist18_rest hm]
    rw [masscost18_kernel]
  rw [masslist18C,he,hw.2,twinlevel18_result zero_lt_one hm ha hd]

end Selection
