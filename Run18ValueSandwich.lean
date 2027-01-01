import Run18ValueCompare
import Run18ValueControl
import Run18BarrierDirect

/-! A uniform second-order estimate. Its error constants are independent
of the mass and of the entropy parameters. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {b c : ℝ}

def value18Main (k b : ℝ) := (1-b)*value18L k + bin18G b

theorem value18_sandwich (hn : 2 < n) (hp : Law p) (ht : TwoMass p 1 (n-1) b c) :
    - (1/(barrier18C * barrier18K (n-1))) ≤
        gaussianWidth p - value18Main (barrier18K (n-1)) b ∧
    gaussianWidth p - value18Main (barrier18K (n-1)) b ≤
      2*barrier18C / barrier18K (n-1) := by
  have hm : 1 < n-1 := by omega
  have hk := barrier18_K_pos hm
  have h := value18_compare (by omega) hp ht (value18L (barrier18K (n-1)))
  exact ⟨(neg_le_neg (one_div_le_one_div_of_le (mul_pos value18_constant hk)
    (value18_hazard hm))).trans h.1,h.2.trans (value18_loss hm)⟩

end Selection
