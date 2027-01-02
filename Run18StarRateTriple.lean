import Run18RareTilt

/-! Exponential moment for two differences sharing one label. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {i j k : Fin n} {t L : ℝ}

def star18Triple (j i k : Fin n) (t : ℝ) (x : Fin n → ℝ) :=
  exp (t * (x i + x k - 2 * x j))

theorem star18_tilt (hi : i ≠ j) (hk : k ≠ j) (h : i ≠ k) (t : ℝ) :
    (∫ x, rare18Tilt t (x i) * rare18Tilt t (x k) * rare18Tilt (-2*t) (x j)
        ∂gaussianSpace n) = exp (-(3*t^2)) := by
  have hu := (canonical_indep n).indepFun_prod_mk (fun l => measurable_pi_apply l)
    i k j hi hk
  have hm : Measurable (fun v : ℝ × ℝ => rare18Tilt t v.1 * rare18Tilt t v.2) := by
    unfold rare18Tilt
    fun_prop
  have hn : Measurable (rare18Tilt (-2*t)) := by unfold rare18Tilt; fun_prop
  obtain ⟨ha,ea⟩ := rare18_pair h t t
  obtain ⟨hb,eb⟩ := rare18_tilt j (-2*t)
  have hd : IndepFun (fun x => rare18Tilt t (x i) * rare18Tilt t (x k))
      (fun x => rare18Tilt (-2*t) (x j)) (gaussianSpace n) := hu.comp hm hn
  refine (hd.integral_mul_of_integrable ha hb).trans ?_
  rw [ea,eb,←exp_add,←exp_add]
  congr 1
  ring

theorem star18_mgf (hi : i ≠ j) (hk : k ≠ j) (h : i ≠ k) (t : ℝ) :
    Integrable (star18Triple j i k t) (gaussianSpace n) ∧
    (∫ x, star18Triple j i k t x ∂gaussianSpace n) = exp (3*t^2) := by
  have he : star18Triple j i k t = fun x =>
      exp (6*t^2) * (rare18Tilt t (x i)*rare18Tilt t (x k)*rare18Tilt (-2*t) (x j)) := by
    funext x
    unfold star18Triple rare18Tilt
    rw [←exp_add,←exp_add,←exp_add]
    congr 1
    ring
  have hv : (∫ x, star18Triple j i k t x ∂gaussianSpace n) = exp (3*t^2) := by
    rw [he,integral_mul_left,star18_tilt hi hk h,←exp_add]
    congr 1
    ring
  refine ⟨?_,hv⟩
  by_contra hn
  exact (exp_pos _).ne' (hv.symm.trans (integral_undef hn))

end Selection
