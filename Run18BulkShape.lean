import Run18BulkMass
import Rank8Shape

/-! Selecting a least leader and a distinct top label works
also when the top mass is repeated. -/
noncomputable section
open Real SharpGap Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {a h D : ℝ} {i j k : Fin n}

theorem PriceSolution.bulk18_top (hs : PriceSolution a h p v) (ha : 1 < a)
    (hp : ∀ l, 0 < p l) (hji : p j ≤ p i) (hne : i ≠ j) :
    ∃ l, p j ≤ p l ∧ v l = 0 ∧ l ≠ j := by
  obtain ⟨l,hl,he⟩ := hs.top
  obtain ⟨_,_,_,hw⟩ := hs.price
  by_cases h : l = j
  · subst l
    exact ⟨i,hji,le_antisymm (hw i (hp i)).1 (he.ge.trans (hs.rank_le ha hl hji)),hne⟩
  refine ⟨l,le_of_not_gt ?_,he,h⟩
  intro ht
  exact (hs.ordered ha hl ht).not_le ((hw j (hp j)).1.trans_eq he.symm)

def Bulk18Head (p : Fin n → ℝ) (δ : ℝ) : Prop :=
  ∃ k, (∀ l, p k ≤ p l) ∧ (∀ l, p k < p l → δ < p l) ∧
    ∃ i j, i ≠ j ∧ p k < p i ∧ p k < p j

theorem PriceSolution.bulk18_shape [NeZero n] (hs : PriceSolution a h p v) (ha : 1 < a)
    (hp : ∀ l, 0 < p l) (hn : ¬rankUpper p)
    (hm : IsLocalMaxOn gaussianWidth
       {q | Law q ∧ entropy a q = h ∧ positiveSupport q = positiveSupport p} p)
    (hd : 0 < D) (hD : D ≤ bulk18Space n (a-1)) :
    Bulk18Head p (exp (-bulk18Budget D)) := by
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ p Finset.univ_nonempty
  have ht (l) := hk l (Finset.mem_univ _)
  obtain ⟨i,j,hkj,hji,hne,hmin⟩ := rank_upper_pair (fun l _ => ht l) hp hn
  obtain ⟨u,hu,hv,he⟩ := hs.bulk18_top ha hp hji hne
  have hl := hs.bulk18_mass ha hp ht hkj hu hv he hm hd hD
  refine ⟨k,ht,?_,i,j,hne,hkj.trans_le hji,hkj⟩
  intro l h
  exact hl.trans_le (hmin l (Finset.mem_filter.mpr ⟨mem_positiveSupport.mpr (hp l),h⟩))

end Selection
