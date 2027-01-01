import Run18FloorAtom
import Run18ValueError

/-! The sandwich from the maximum problem also holds with one *small*
exception, including the endpoint at which the distinction disappears. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Set
namespace Selection

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {i : Fin n} {c : ℝ}

theorem Floor18Atom.compare (s : Floor18Atom p i c) (hn : 1 < n) (v : ℝ) :
    -(1/((↑(n-1 : ℕ) : ℝ)*gaussianOmega v)) ≤
        gaussianWidth p - ((1-p i)*v + bin18G (p i)) ∧
    gaussianWidth p - ((1-p i)*v + bin18G (p i)) ≤ (↑(n-1 : ℕ) : ℝ)*clip10U v := by
  have hr : Active p id := ⟨s.pos,fun _ _ => rfl⟩
  obtain ⟨a,ha⟩ := bin18_optimal s.law hr (fun i => measurable_pi_apply i)
    (canonical_indep n) (canonical_map n)
  change gaussianWidth p = (∫ x, bin18Max a x ∂gaussianSpace n) - ∑ j, p j*a j at ha
  have hb := (s.mass hn).1
  have hu := value18_upper s.law i hb v
  rw [s.charge hn a] at ha
  exact ⟨by linarith only [ha,value18_basic hn i a v hb],by linarith only [hu]⟩

theorem Floor18Atom.error (s : Floor18Atom p i c) (hn : 2 < n) :
    |gaussianWidth p - value18Main (barrier18K (n-1)) (p i)| ≤
      √(2*π)/barrier18K (n-1) := by
  have hm : 1 < n-1 := by omega
  have hk := barrier18_K_pos hm
  have h := s.compare (by omega) (value18L (barrier18K (n-1)))
  have hl := (neg_le_neg (one_div_le_one_div_of_le (mul_pos value18_constant hk)
    (value18_hazard hm))).trans h.1
  rw [div_mul_eq_div_div,value18_size.2] at hl
  apply abs_le.mpr
  exact ⟨hl,(h.2.trans (value18_loss hm)).trans
    (div_le_div_of_nonneg_right value18_size.1 hk.le)⟩

end Selection
