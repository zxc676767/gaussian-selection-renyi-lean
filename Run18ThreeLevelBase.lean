import Orbit11Path
import Orbit12Sorted

/-! Sorted ternary laws on a fixed Rényi level. No positivity or strict ordering is required at the endpoints. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p q r : Fin 3 → ℝ} {x y z : ℝ}

def ThreeLevel18 (α h : ℝ) (p : Fin 3 → ℝ) : Prop :=
  Law p ∧ entropy α p = h ∧ p 1 ≤ p 0 ∧ p 2 ≤ p 1

theorem ThreeLevel18.total (hp : ThreeLevel18 α h p) : p 0 + p 1 + p 2 = 1 := by
  simpa only [Fin.sum_univ_three] using hp.1.2

theorem ThreeLevel18.power (hp : ThreeLevel18 α h p) (ha : 1 < α) :
    (p 0)^α + (p 1)^α + (p 2)^α = exp ((1-α)*h) := by
  simpa only [Fin.sum_univ_three] using (entropy_fiber_eq_power hp.1 ha h).mp hp.2.1

theorem threelevel18_sort (hp : Law p) (he : entropy α p = h) :
    ThreeLevel18 α h (orbit12Sort p) := by
  exact ⟨law_permute hp (Tuple.sort (-p)),(entropy_permute _ _ (Tuple.sort (-p))).trans he,
    orbit12_sorted p (show (0:Fin 3) ≤ 1 by decide),orbit12_sorted p (show (1:Fin 3) ≤ 2 by decide)⟩

theorem ThreeLevel18.rigid (hp : ThreeLevel18 α h p) (hq : ThreeLevel18 α h q)
    (ha : 1 < α) (hx : p 0 ≤ q 0) (hz : q 2 ≤ p 2) : p = q := by
  obtain ⟨he,hf⟩ := orbit11_no_exchange ha (k:=1) (l:=1) (m:=1) one_pos zero_le_one one_pos
    (hp.1.1 1) (hq.1.1 1) (hq.1.1 2) hp.2.2.1 hp.2.2.2 hx hz
    (by simpa only [one_mul] using hp.total) (by simpa only [one_mul] using hq.total)
    (by simpa only [one_mul] using (hp.power ha).trans (hq.power ha).symm)
  funext i
  fin_cases i
  · exact he
  · change p 1 = q 1
    linarith only [he,hf,hp.total,hq.total]
  exact hf.symm

end Selection
