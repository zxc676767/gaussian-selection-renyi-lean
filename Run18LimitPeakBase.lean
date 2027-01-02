import Run18FillExists
import Run18ShiftPairLargest
import Run18SplitGainBase

/-! Equal and split profiles on a tail of length c+1. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {c : ℕ} {p : Fin (c+1) → ℝ} {i j : Fin (c+1)} {m t : ℝ}

def limitpeak18Equal (c : ℕ) (m : ℝ) (_ : Fin (c+1)) := m/((c:ℝ)+1)
def limitpeak18Split (t : ℝ) (i k : Fin (c+1)) := if k = i then t else 1/t
def limitpeak18Maxima (c : ℕ) (m : ℝ) :=
  {p ∈ shiftpair18Set (c+1) m | IsMaxOn shiftpair18Cost (shiftpair18Set (c+1) m) p}

theorem limitpeak18_equal (c : ℕ) (hm : 0 < m) :
    limitpeak18Equal c m ∈ shiftpair18Set (c+1) m := by
  simpa only [limitpeak18Equal,Nat.cast_add,Nat.cast_one] using (fill18_const (d := c+1) hm)

theorem limitpeak18_sum (t : ℝ) (i : Fin (c+1)) (f : ℝ → ℝ) :
    ∑ k, f (limitpeak18Split t i k) = f t+c*f (1/t) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have he : ∑ k ∈ Finset.univ.erase i, f (limitpeak18Split t i k) =
      ∑ _k ∈ Finset.univ.erase i, f (1/t) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [limitpeak18Split,if_neg (Finset.mem_erase.mp hk).1]
  rw [he,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel,limitpeak18Split,if_pos rfl,add_comm]

end Selection
