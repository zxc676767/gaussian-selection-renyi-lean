import List11Growth
import DualCdf

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n]

theorem stable11_uniform (n : ℕ) [NeZero n] :
    gaussianWidth (nearUniform n) =
      ∫ x, supportMax (nearUniform_law (NeZero.pos n)) 0 x ∂gaussianSpace n := by
  have hp := nearUniform_law (NeZero.pos n)
  have hr : Active (nearUniform n) id :=
    ⟨nearUniform_pos (NeZero.pos n),fun _ _ => rfl⟩
  obtain ⟨hi,hz,ht⟩ := canonical_scores n
  let Z : Fin n → (Fin n → ℝ) → ℝ := fun j x => x j
  let I := rule (nearUniform n) Z 0
  have hm : Measurable I := rule_measurable (fun j => measurable_pi_apply j) _ _
  let q := pickMass (gaussianSpace n) I
  have hq : Law q := mass_law _ hm
  let w := faceB (gaussianSpace n) Z id 0
  have hu (r : Fin n → ℝ) (h : Law r) : gaussianWidth r ≤ w := by
    have h1 := width_le_cost hi hz h 0
    simp only [cost,Pi.zero_apply,mul_zero,Finset.sum_const_zero,sub_zero] at h1
    exact h1
  have he : reward (gaussianSpace n) Z I = w := by
    unfold reward w faceB surplus
    apply integral_congr_ae
    filter_upwards [rule_wins ht hr 0] with x hx
    simpa only [Pi.zero_apply,add_zero] using (hx.top hr).symm
  have hl : w ≤ gaussianWidth q := he.ge.trans (reward_le_width hi hm rfl)
  have hmax : IsMaxOn gaussianWidth {p : Fin n → ℝ | Law p} q :=
    isMaxOn_iff.mpr (fun r h => (hu r h).trans hl)
  have hqu : q = nearUniform n := by
    ext i
    simpa only [nearUniform,one_div] using simplex_max_uniform
      (gaussianWidth_strictConcave n) gaussianWidth_perm hq hmax i
  rw [← faceB_supportMax hp hr,← hqu]
  exact le_antisymm (hu q hq) hl

end Selection
