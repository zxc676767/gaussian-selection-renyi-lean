import Run18OrderPeakBase
import Orbit12Sorted
import Run18TailFlatLeader

/-! After sorting a law with one leader and a full equal tail, all the nonleading indices form the lower mass class. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l : ℕ} {p q : Fin n → ℝ} {a b c d x y u v s t h z w : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem ordpeak18_flat {q : Fin (n+1) → ℝ} (hs : Antitone q) (H : TwoPattern q 1 n) :
    ∃ b, ordpeak18Flat q b := by
  obtain ⟨c,b,K⟩ := H
  have he := tailflat18_top (j:=0) K Nat.one_pos (fun i => hs (orbit12_zero_le i))
  have hb : b < q 0 := K.2.1.trans_eq he.symm
  have hc : massClass q b = Finset.univ.erase 0 := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
      rintro rfl
      exact hb.ne' (mem_massClass.mp hi)
    simp [K.2.2.2.1]
  refine ⟨b,K.1,hb,fun i hi => mem_massClass.mp ?_⟩
  rw [hc]
  exact Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩

theorem ordpeak18_ne {p q : Fin (n+1) → ℝ} (hp : ¬TwoPattern p 1 n)
    (hq : TwoPattern q 1 n) : orbit12Sort p ≠ orbit12Sort q := by
  intro he
  have hs : TwoPattern (orbit12Sort q) 1 n := hq.perm (Tuple.sort (-q))
  rw [← he] at hs
  have ht := hs.perm (Tuple.sort (-p)).symm
  have hz : orbit12Sort p ∘ (Tuple.sort (-p)).symm = p := by
    funext i
    simp [orbit12Sort]
  rw [hz] at ht
  exact hp ht

end Selection
