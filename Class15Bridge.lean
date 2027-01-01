import Triad12Wide
import List12Finite
import Hessian12Closed

noncomputable section
open Set Real Filter
open scoped Topology
namespace Selection

/-- Necessary simultaneous restrictions on a three-level minimum.
The order and entropy bounds are strict. -/
def Open15Case (n : ℕ) (α h : ℝ) :=
  3 ≤ n ∧ α ∈ Ioo 1.135 sweep11Right ∧
    h ∈ Ioo (binary10Edge α (4/5)) (log 3-0.00000036)

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

theorem class15_exception (hw : Triad12Full) (ha : 1 < α) (hp : Law p)
    (he : entropy α p = h) (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p)
    (h3 : 2 < (positiveMasses p).card) :
    Open15Case n α h ∧ (positiveSupport p).card = 3 ∧
    ∃ x ∈ Ioc (0:ℝ) (23/12), ∃ y ∈ Ioc (0:ℝ) 4,
      0.006 < x+y ∧ x+y < 4 ∧ hess12Test x y (α-1) ≤ 0 := by
  obtain ⟨v,hs⟩ := curve10_face_solution ha hp he hm
  have hl : 1.135 < α := by
    by_contra! hle
    exact h3.not_le (hs.triad12_wide_exclusion hw ha (by linarith only [hle]) hm)
  obtain ⟨ht,hh,_⟩ := gaussian_sweep11_local ha hp he hm h3
  obtain ⟨_,hn,hx⟩ := gaussian_hess12_obstruction ha hp he hm h3
  have hsize := Finset.card_le_univ (positiveSupport p)
  rw [hn,Fintype.card_fin] at hsize
  exact ⟨⟨hsize,⟨hl,ht.2⟩,hh⟩,hn,hx⟩

theorem class15_pure (hw : Triad12Full) (ha : 1 < α) (hcase : ¬ Open15Case n α h) :
    List12PureHyp n α h := by
  intro q hq he hm
  have hloc : IsLocalMinOn gaussianWidth (full10Face α h q) q := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact isMinOn_iff.mp hm r ⟨hr.1,hr.2.1⟩
  exact le_of_not_gt fun h3 => hcase (class15_exception hw ha hq he hloc h3).1

end Selection
