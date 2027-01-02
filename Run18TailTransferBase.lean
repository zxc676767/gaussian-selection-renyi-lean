import Run18TailWidthBase
import Orbit11Winners

/-! A tolerance in centered width units. The zero tolerance case
recovers the original exact comparison whenever the center is positive. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

def tailpass18Approx (upper : Bool) (u h δ : ℝ) (p : Fin (n+1) → ℝ) :=
  ∀ q : Fin (n+1) → ℝ, Law q → entropy (1+u) q = h →
    if upper then tailwidth18Z q u h ≤ tailwidth18Z p u h + δ
    else tailwidth18Z p u h ≤ tailwidth18Z q u h + δ

theorem tailpass18_zero (hk : 0 < centerlaw18K u) :
    Orbit11Opt upper (1+u) h p ↔
      Law p ∧ entropy (1+u) p = h ∧ tailpass18Approx upper u h 0 p := by
  unfold Orbit11Opt tailpass18Approx
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  cases upper
  · simp only [Bool.false_eq_true,if_false,add_zero,tailwidth18_order hk]
    exact ⟨fun ht q hq he => ht (show q ∈ {z | Law z ∧ entropy (1+u) z = h} from ⟨hq,he⟩),
      fun ht q hq => ht q hq.1 hq.2⟩
  simp only [if_true,add_zero,tailwidth18_order hk]
  exact ⟨fun ht q hq he => ht (show q ∈ {z | Law z ∧ entropy (1+u) z = h} from ⟨hq,he⟩),
    fun ht q hq => ht q hq.1 hq.2⟩

end Selection
