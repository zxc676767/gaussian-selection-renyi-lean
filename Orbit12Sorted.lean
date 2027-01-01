import Orbit12Upper
import Orbit12Lower
import BinaryLaw
import Mathlib.Data.Fin.Tuple.Sort

/-! Weak movement of both full optimizing sets at fixed width.
Equality at the leading mass already forces identical sorted laws. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} [NeZero n] {p q : Fin n → ℝ} {α γ w : ℝ} {b : Bool}

def orbit12Sort (p : Fin n → ℝ) := p ∘ Tuple.sort (-p)

omit [NeZero n] in
theorem orbit12_sorted (p : Fin n → ℝ) : Antitone (orbit12Sort p) := by
  intro i j hij
  exact neg_le_neg_iff.mp (Tuple.monotone_sort (-p) hij)

theorem orbit12_sort_lead (p : Fin n → ℝ) (i : Fin n) : p i ≤ orbit12Sort p 0 := by
  have h := orbit12_sorted p (orbit12_zero_le ((Tuple.sort (-p)).symm i))
  simpa only [orbit12Sort,Function.comp_apply,Equiv.apply_symm_apply] using h

theorem Orbit12Winner.sort (hp : Orbit12Winner b α w p) :
    Orbit12Winner b α w (orbit12Sort p) := by
  let σ := Tuple.sort (-p)
  have he : entropy α (orbit12Sort p) = entropy α p := entropy_permute α p σ
  obtain ⟨hl,hw,hm⟩ := hp
  refine ⟨law_permute hl σ,(gaussianWidth_perm p σ).trans hw,?_⟩
  cases b
  · have ht : IsMaxOn (entropy α) {r | Law r ∧ gaussianWidth r = w} p := hm
    exact isMaxOn_iff.mpr fun r hr => (isMaxOn_iff.mp ht r hr).trans_eq he.symm
  have ht : IsMinOn (entropy α) {r | Law r ∧ gaussianWidth r = w} p := hm
  exact isMinOn_iff.mpr fun r hr => he.trans_le (isMinOn_iff.mp ht r hr)

def orbit12Leaders (p : Fin n → ℝ) := Finset.univ.filter fun i => p i = p 0

theorem Orbit12High.leaders (T : Orbit12High p) (U : Orbit12High q)
    (hw : gaussianWidth p = gaussianWidth q) (ht : p 0 ≤ q 0) :
    orbit12Leaders q ⊆ orbit12Leaders p := by
  rcases ht.eq_or_lt with h|h
  · rw [T.same U hw h]
  intro i hi
  have he := (Finset.mem_filter.mp hi).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have hle := T.sorted (orbit12_zero_le i)
  refine hle.eq_or_lt.resolve_right ?_
  intro hl
  have hmin := T.raise U hw h.le i ((hle.trans_lt h).trans_eq he.symm) hl
  have hq : q i < p 0 := orbit12_under T.law U.law T.sorted h
    (fun k hk => False.elim (hk.not_le (hmin k)))
  exact h.asymm (he.symm.trans_lt hq)

theorem orbit12_upper_order (hw : 0 < w) (ha : 1 < α) (hg : α < γ)
    (hp : Orbit12Winner true α w p) (hq : Orbit12Winner true γ w q) :
    let P := orbit12Sort p
    let Q := orbit12Sort q
    P 0 ≤ Q 0 ∧ (P 0 = Q 0 → P = Q) ∧ orbit12Leaders Q ⊆ orbit12Leaders P := by
  have hl := orbit12_high ha hw (orbit12_sorted p) hp.sort
  have hr := orbit12_high (ha.trans hg) hw (orbit12_sorted q) hq.sort
  have he := hp.sort.2.1.trans hq.sort.2.1.symm
  have ht : orbit12Sort p 0 ≤ orbit12Sort q 0 := by
    by_contra! h
    have hm : IsMinOn (entropy α) {r | Law r ∧ gaussianWidth r = w} (orbit12Sort p) :=
      hp.sort.2.2
    have hn : IsMinOn (entropy γ) {r | Law r ∧ gaussianWidth r = w} (orbit12Sort q) :=
      hq.sort.2.2
    exact ((hr.spread hl he.symm h).orders ha hg
      (isMinOn_iff.mp hm _ ⟨hq.sort.1,hq.sort.2.1⟩)).not_le
        (isMinOn_iff.mp hn _ ⟨hp.sort.1,hp.sort.2.1⟩)
  exact ⟨ht,hl.same hr he,hl.leaders hr he ht⟩

theorem orbit12_lower_order (hw : 0 < w) (ha : 1 < α) (hg : α < γ)
    (hp : Orbit12Winner false α w p) (hq : Orbit12Winner false γ w q) :
    let P := orbit12Sort p
    let Q := orbit12Sort q
    Q 0 ≤ P 0 ∧ (P 0 = Q 0 → P = Q) := by
  obtain ⟨_,_,hl⟩ := orbit12_low ha hw (orbit12_sorted p) hp.sort
  obtain ⟨_,_,hr⟩ := orbit12_low (ha.trans hg) hw (orbit12_sorted q) hq.sort
  have he := hp.sort.2.1.trans hq.sort.2.1.symm
  refine ⟨?_,hl.same hr he⟩
  by_contra! h
  have hm : IsMaxOn (entropy α) {r | Law r ∧ gaussianWidth r = w} (orbit12Sort p) :=
    hp.sort.2.2
  have hn : IsMaxOn (entropy γ) {r | Law r ∧ gaussianWidth r = w} (orbit12Sort q) :=
    hq.sort.2.2
  exact ((hl.spread hr he h).orders ha hg (isMaxOn_iff.mp hm _ ⟨hq.sort.1,hq.sort.2.1⟩)).not_le
    (isMaxOn_iff.mp hn _ ⟨hp.sort.1,hp.sort.2.1⟩)

end Selection
