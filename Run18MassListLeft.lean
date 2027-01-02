import Run18MassListBlock

/-! Reflection identifies the distinguished small coordinate and its full cost on the first feasible support. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory ProbabilityTheory
variable {x y a b : ℝ} {f w : ℝ → ℝ}
variable {r j : ℕ} {p : Fin n → ℝ}

theorem masslist18_left (ha : 1 < α) (hm : 0 < m) (hh : log m < h)
    (hu : h < log (1+(m:ℝ))) (hn : m+0+1 ≤ n) :
    masslist18P n false m α h = orbit11Point α h (1/2) hn ∧
      masslist18C false m α h = orbit11Track m 0 1 α h (1/2) ∧
      IntegrableOn (masscost18L (masscost18F m) (masslist18M false m α h)) (Ioi 0) := by
  obtain ⟨d,hd,rfl⟩ := twininverse18_exists hm zero_lt_one ha (h:=h)
    ⟨hh,by simpa only [Nat.cast_one,add_comm (m:ℝ)] using hu⟩
  have he : masslist18M false m α (twinlevel18H m 1 α d) = masscost18F m (-d) := by
    rw [twinlevel18_reflect]
    exact masscut18_nonpos ha hm (neg_nonpos.mpr hd.le)
  have hw := masscost18_result hm (-d)
  refine ⟨?_,?_,by rw [he]; exact hw.1⟩
  · simp only [masslist18P,he,Bool.false_eq_true,if_false,orbit11Point,if_neg one_ne_zero,
      orbit11_direct_scale (twinlevel18_shape hm zero_lt_one) ha
        (twinlevel18_scale hm zero_lt_one ha hd),masslist18_ray,masslist18_rest hm]
    rw [masscost18_kernel,twinray18_mass 1 m (-d),neg_neg,twinray18_mass m 1 d]
  rw [masslist18C,he,hw.2,twinlevel18_result hm zero_lt_one ha hd,twinray18_reflect m 1 d]

end Selection
