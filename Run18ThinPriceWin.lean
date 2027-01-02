import Run18ThinPriceTilt

/-! If the highest priced follower does not win after exceeding the leader by the prescribed margin, a distinct follower must exceed it as well. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {n : ℕ} {p c : Fin n → ℝ} {i j k : Fin n} {L t z x s : ℝ}

def thinprice18S (p : Fin n → ℝ) (j i : Fin n) (L : ℝ) (v : Fin n → ℝ) :=
  ∑ k ∈ (star18Set p j).erase i, thinprice18W j i k L v

theorem thinprice18_win (hi : i ∈ star18Set p j) (hL : 0 ≤ L)
    (hg : c j - c i ≤ L) (hc : ∀ k ∈ star18Set p j, c k ≤ c i)
    {v : Fin n → ℝ} (hw : Wins p (fun k => v k + c k) k)
    (hv : v j - v i < -L) (hne : k ≠ i) : 1 ≤ thinprice18S p j i L v := by
  have hv' : v i + c i < v k + c k :=
    hw.2 i (mem_positiveSupport.mp (Finset.mem_erase.mp hi).2) hne.symm
  have hk : k ≠ j := by
    rintro rfl
    linarith only [hv',hg,hv]
  have hm : k ∈ star18Set p j :=
    Finset.mem_erase.mpr ⟨hk,mem_positiveSupport.mpr hw.1⟩
  have hs : 1 ≤ thinprice18W j i k L v :=
    thinprice18_one hL (by linarith only [hv]) (by linarith only [hc k hm,hv,hv'])
  exact hs.trans (Finset.single_le_sum (f:=fun k => thinprice18W j i k L v)
    (fun _ _ => thinprice18_nonneg _ _ _ _ _) (Finset.mem_erase.mpr ⟨hne,hm⟩))

end Selection
