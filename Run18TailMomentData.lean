import Run18TailMassBounds
import Run18RecoverTailPower

/-! Scalar data for an arbitrary law with a marked largest atom.
Only a single conditional power sum is needed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {q : Fin n → ℝ} {u x h w r m v : ℝ}

def tailmoment18K (u : ℝ) (q : Fin n → ℝ) := ∑ i, q i ^ (1+u)

structure TailMoment18 (u h x w : ℝ) : Prop where
  pos : 0 < u
  tail : x ∈ Ioo (0:ℝ) 1
  cap : x ≤ h
  weight : w ∈ Icc (0:ℝ) 1
  power : (1-x)^(1+u)+w*x^(1+u) = exp (-(u*h))

theorem tailmoment18_data (hq : Law q) (hu : 0 < u) (hx : x ∈ Ioo (0:ℝ) (1/2))
    (he : entropy (1+u) (recovertail18P q x) = h) :
    TailMoment18 u h x (tailmoment18K u q) := by
  have ha := lt_add_of_pos_right (1:ℝ) hu
  have hc := Ioo_subset_Icc_self hx
  have hp := recovertail18_law hq hc
  have hh := tailmass18_small hp hu he (recovertail18_leader hq hc)
  rw [recovertail18_zero,sub_sub_cancel] at hh
  have ht := tailmass18_power hp hu he
  rw [recovertail18_power hq _ hx.1.le] at ht
  exact ⟨hu,⟨hx.1,by linarith only [hx.2]⟩,hh,
    ⟨(power_sum_pos hq _).le,power_sum_le_one hq ha⟩,ht⟩

end Selection
