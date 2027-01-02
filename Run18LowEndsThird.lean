import Run18BandTestChoose
import Orbit11Rows

/-! On the full support a unique runner-up leaves a nonempty third
block, if there are at least three labels. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u T η : ℝ}

theorem BandTest18Pair.remaining (H : BandTest18Pair p a h i j) :
    ((Finset.univ.erase i).erase j).card = n-2 := by
  have hne : j ≠ i := fun e => H.lt.ne (congrArg p e)
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ j⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
  omega

theorem lowends18_cover (hp : ∀ i, 0 < p i) (hc : (positiveMasses p).card ≤ 3)
    (hl : p k < p j) (ht : p j < p i) :
    ∀ r, p r = p i ∨ p r = p j ∨ p r = p k ∨ p r = 0 := by
  have hh (l) : p l ∈ positiveMasses p := mem_positiveMasses.mpr ⟨l,hp l,rfl⟩
  have hs : ({p i,p j,p k} : Finset ℝ) ⊆ positiveMasses p := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> exact hh _
  have he := Finset.eq_of_subset_of_card_le hs (hc.trans (by
    simp [ht.ne',hl.ne',(hl.trans ht).ne']))
  intro r
  have hr := hh r
  rw [← he] at hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  exact hr.imp_right fun h => h.imp_right Or.inl

end Selection
