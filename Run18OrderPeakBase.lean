import Run18GroupTangent
import Orbit12Spread

/-! A finite law with equal followers has the least power sum under a lower bound on its leading mass. The argument also permits zero coordinates in the competing law. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l : ℕ} {p q : Fin n → ℝ} {a b c d x y u v s t h z w : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

variable [NeZero n]

def ordpeak18Flat (q : Fin n → ℝ) (b : ℝ) :=
  0 < b ∧ b < q 0 ∧ ∀ i, i ≠ 0 → q i = b

theorem ordpeak18_weak (ha : 1 < a) (hp : Law p) (hq : Law q) (hb : ordpeak18Flat q b)
    (hl : q 0 ≤ p 0) : ∑ i, (q i)^a ≤ ∑ i, (p i)^a := by
  have hm (i : Fin n) :
      (q i)^a + a*b^(a-1)*(p i-q i) ≤ (p i)^a := by
    by_cases hi : i = 0
    · subst i
      have hw := Real.rpow_le_rpow hb.1.le hb.2.1.le (sub_nonneg.mpr ha.le)
      apply le_trans _ (group18_tangent (hp.1 0) (hb.1.trans hb.2.1) ha)
      exact add_le_add_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw (zero_lt_one.trans ha).le) (sub_nonneg.mpr hl)) _
    rw [hb.2.2 i hi]
    exact group18_tangent (hp.1 i) hb.1 ha
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hm i)
  rwa [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,hp.2,hq.2,
    sub_self,mul_zero,add_zero] at ht

end Selection
