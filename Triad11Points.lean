import Triad11Failure
import RegWitness

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

def Triad11Points (β : ℝ) (J : ℝ → ℝ) (L : ℝ) : Prop :=
  (∃ b ∈ Ioo (0:ℝ) L, β = 1-triad11Q J b) ∧
  (∃ a ∈ Icc (0:ℝ) L, Triad11Fail β J a)

omit [NeZero n] in
theorem PriceSolution.triad11_points (hs : PriceSolution α h u c) (ha : 1 < α)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hw : Triad11Witness α u c i j k) :
    Triad11Points (α-1) (gaussianJ u c) (-c j) := by
  obtain ⟨_,hx,hy,hl,hr,Λ,hΛ,hx',hy',ht⟩ := hw
  have hb := sub_pos.mpr ha
  have hp := log_pos ((one_lt_div (hj.trans hjk)).mpr hki)
  have hq := log_pos ((one_lt_div hj).mpr hjk)
  obtain ⟨b,hb',he⟩ := reg_contact hs.law hp hq hx hy hb hx' hy' hl hr
  have hsum : -c k+(c k-c j) = -c j := by ring
  have hf := triad11_cut hs.law hx hy hb hΛ hl hr hx' hy' ht
  rw [hsum] at hb' hf
  refine ⟨⟨b,hb',?_⟩,hf⟩
  exact mul_right_cancel₀ (pow_pos (gaussianM_pos hs.law c b) 2).ne'
    (he.symm.trans (triad11_normM hs.law c b).1)

theorem gaussian_triad11_points (ha : 1 < α) (hp : Law u) (he : entropy α u = h)
    (hm : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u)
    (h3 : 2 < (positiveMasses u).card) :
    ∃ c, PriceSolution α h u c ∧ ∃ i j k, 0 < u j ∧ u j < u k ∧ u k < u i ∧
      (∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k) ∧
      (∀ l, 0 < u l → c l ∈ Icc (c j) 0) ∧ Triad11Points (α-1) (gaussianJ u c) (-c j) := by
  obtain ⟨v,hs,i,j,k,hj,hjk,hki,hmid,hw⟩ := gaussian_triad11_tilt ha hp he hm h3
  refine ⟨v,hs,i,j,k,hj,hjk,hki,hmid,?_,hs.triad11_points ha hj hjk hki hw⟩
  obtain ⟨top,hx,hy,_⟩ := hw
  intro l hl
  rcases eq_or_ne l i with rfl|hli
  · exact ⟨by linarith only [top,hx,hy],top.le⟩
  rcases eq_or_ne l j with rfl|hlj
  · exact ⟨le_rfl,by linarith only [hx,hy]⟩
  have hEq := hmid l hl hli hlj
  obtain ⟨T,η,hf⟩ := hs.affine ha
  have heq : v l = v k := by
    rw [(hf.price l hl).2.2,(hf.price k (hj.trans hjk)).2.2,hEq]
  rw [heq]
  exact ⟨by linarith only [hy],by linarith only [hx]⟩

end Selection
