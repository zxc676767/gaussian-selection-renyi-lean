import PathFace
import DualDiagonal

/-! Second variation for arbitrary tangent vectors. No derivative of
the optimizer, entropic path, or dual Hessian is part of the input. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} [NeZero n] {p c d : Fin n → ℝ} {α h T η : ℝ} {i j : Fin n}

def diagonalTest (α T : ℝ) (p c d : Fin n → ℝ) : Prop :=
  0 ≤ ∑ k ∈ positiveSupport p,
    (T*(α-1)*(p k)^(α-1-1) - 1/deriv (gaussianJ p c) (c k))*(d k)^2

theorem PriceSolution.tangent_min (hs : PriceSolution α h p c) (ha : 1 < α)
    (hi : 0 < p i) (hj : 0 < p j) (hne : p i ≠ p j)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p)
    (hc : ∀ k ∈ positiveSupport p, c k = η + T * (p k)^(α-1))
    (hd : ∑ k, d k = 0) (he : ∑ k, (p k)^(α-1)*d k = 0)
    (hz : ∀ k, p k = 0 → d k = 0) :
    diagonalTest α T p c d := by
  obtain ⟨u,w,h0,hw0,hc',hf,hv,hw⟩ := path_face hs.law hi hj hne ha hd he hz
  subst p
  subst d
  obtain ⟨r,hr⟩ := active_exists hs.law
  rw [hs.level] at hf
  exact hs.dual_diagonal (w := w) hr ha hm hc' hf
    (hv.mono fun t ht k _ => ht k) (fun k _ => hw k) hc

theorem gaussian_min_second (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hi : 0 < p i) (hj : 0 < p j) (hne : p i ≠ p j)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    ∃ c T η, PriceSolution α h p c ∧ 0 < T ∧
      (∀ k ∈ positiveSupport p, c k = η + T * (p k)^(α-1)) ∧
      ∀ d : Fin n → ℝ, (∑ k, d k = 0) → (∑ k, (p k)^(α-1)*d k = 0) →
        (∀ k, p k = 0 → d k = 0) → diagonalTest α T p c d := by
  obtain ⟨c,hs⟩ := min_solution ha hp he hm
  obtain ⟨T,η,hT,hc⟩ := hs.price
  have hc' := fun k (hk : k ∈ positiveSupport p) => (hc k (mem_positiveSupport.mp hk)).2
  have hl : IsMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p :=
    isMinOn_iff.mpr fun q hq => isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  exact ⟨c,T,η,hs,hT,hc',fun _ => hs.tangent_min ha hi hj hne (by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp hl q hq) hc'⟩

end Selection
