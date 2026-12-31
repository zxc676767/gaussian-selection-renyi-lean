import Triad11Profile

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

def Triad11Witness (α : ℝ) (u c : Fin n → ℝ) (i j k : Fin n) : Prop :=
  let β := α-1
  let p := log (u i/u k)
  let q := log (u k/u j)
  let x := -c k
  let y := c k-c j
  c i = 0 ∧ 0 < x ∧ 0 < y ∧ logGap (gaussianJ u c) x = p ∧
    logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q ∧
    ∃ Λ, 0 < Λ ∧ β*x = Λ*(exp (β*p)-1) ∧ β*y = Λ*(1-exp (-(β*q))) ∧
      Triad11Tilt x y (exp (-((1-β)*p))) (exp ((1-β)*q)) (triad11G u c β Λ x)

theorem PriceSolution.triad11_tilt (hs : PriceSolution α h u c) (ha : 1 < α)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    Triad11Witness α u c i j k := by
  obtain ⟨htop,hx,hy,hm1,_,_,_,_,_,_,_,_,Λ,hΛ,hx',hy',_,hD,_,ht,_⟩ :=
    hs.curve10_final_variation quad10_closed ha hj hjk hki hm hmin
  let x := -c k
  let y := c k-c j
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hl : logGap (gaussianJ u c) x = log (u i/u k) := by
    unfold x
    rw [logGap, neg_neg,← htop,← hs.mass i hi,← hs.mass k hk]
  have hr : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = log (u k/u j) := by
    rw [hl,logGap,show -(x+y) = c j by unfold x y;ring,
      ← htop,← hs.mass i hi,← hs.mass j hj,
      log_div hi.ne' hj.ne',log_div hi.ne' hk.ne',log_div hk.ne' hj.ne']
    ring
  refine ⟨htop,hx,hy,hl,hr,Λ,hΛ,hx',hy',
    triad11_obstruction hs.law hx hy (sub_pos.mpr ha) hΛ hl hr hx' hy' ?_⟩
  exact ht.trans ((div_le_div_of_nonneg_left
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hD.le)) zero_lt_one hm1).trans_eq (div_one _))

theorem gaussian_triad11_tilt (ha : 1 < α) (hp : Law u) (he : entropy α u = h)
    (hm : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u)
    (h3 : 2 < (positiveMasses u).card) :
    ∃ c, PriceSolution α h u c ∧ ∃ i j k, 0 < u j ∧ u j < u k ∧ u k < u i ∧
      (∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k) ∧ Triad11Witness α u c i j k := by
  obtain ⟨v,hs⟩ := curve10_face_solution ha hp he hm
  obtain ⟨i,j,k,hj,hjk,hki,hmid⟩ :=
    (hs.full10_min_shape ha (hs.full10_window quad10_closed) hm).labels h3
  exact ⟨v,hs,i,j,k,hj,hjk,hki,hmid,hs.triad11_tilt ha hj hjk hki hmid hm⟩

end Selection
