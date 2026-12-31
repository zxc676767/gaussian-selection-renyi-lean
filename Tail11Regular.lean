import Inter11Class

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open Profiles
variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

theorem PriceSolution.tail11_regular (hs : PriceSolution α h u c)
    (ha : 1 < α) (hu : α ≤ 1.25)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    let M := gaussianM u c
    (∀ s ∈ Icc 0 (-c j), M s * deriv (deriv M) s < 2*(deriv M s)^2) ∧
    (∀ b : ℝ, ∀ s ∈ Icc 0 (-c j), 0 < regMargin M b s) ∧
    (∀ b : ℝ, ¬regFailure u c b (-c j)) := by
  let M := gaussianM u c
  have hv : M (-c j) ≤ 5 ∨ 5/4 ≤ M (-c j)-(-c j) := by
    rcases le_total 1.1 α with hb|hb
    · exact (((hs.reg_face ha hu hj hjk hki hm hmin).2.1 hb).2.2.2).imp
        (fun h => h.le) (fun h => h.le)
    by_contra! hbad
    exact hs.inter11_endpoint ha hb hj hjk hki hm hmin hbad.1.le hbad.2.le
  have hc (s : ℝ) (ht : s ∈ Icc 0 (-c j)) :=
    hs.inter11_regular_sign hv ht.1 ht.2
  have hg (b s : ℝ) (ht : s ∈ Icc 0 (-c j)) : 0 < regMargin M b s := by
    unfold regMargin M
    linarith only [hc s ht,sq_nonneg (b*(gaussianM u c s)^2-deriv (gaussianM u c) s)]
  refine ⟨hc,hg,?_⟩
  rintro b ⟨s,ht,hh,_⟩
  exact (hg b s ⟨ht.1.le,ht.2.le⟩).not_le hh

end Selection
