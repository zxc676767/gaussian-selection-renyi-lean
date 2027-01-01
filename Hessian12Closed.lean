import Hessian12Gap

noncomputable section
open Set Real
namespace Selection

open SharpGap
variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

/-- No integration in the order variable is required. The stopping test is
the sign of a single normalized scalar function. -/
def Hess12Positive : Prop :=
  ∀ x ∈ Ioc (0:ℝ) (23/12), ∀ y ∈ Ioc (0:ℝ) 4,
    ∀ t ∈ Icc (1/14:ℝ) (1/4), 0 < hess12Test x y t

set_option maxHeartbeats 1200000 in
theorem gaussian_hess12_obstruction (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p)
    (h3 : 2 < (positiveMasses p).card) :
    α-1 ∈ Icc (1/14:ℝ) (1/4) ∧ (positiveSupport p).card = 3 ∧
    ∃ x ∈ Ioc (0:ℝ) (23/12), ∃ y ∈ Ioc (0:ℝ) 4,
      0.006 < x+y ∧ x+y < 4 ∧ hess12Test x y (α-1) ≤ 0 := by
  obtain ⟨⟨hl,hu⟩,_,_⟩ := gaussian_sweep11_local ha hp he hm h3
  unfold sweep11Left at hl
  unfold sweep11Right at hu
  have hh : α ≤ 1.25 := by linarith only [hu,triad_interval.2]
  obtain ⟨v,hs,i,j,k,hj,hjk,hki,hmid,_,hpnt⟩ := gaussian_triad11_points ha hp he hm h3
  obtain ⟨_,hn,_,hx',_⟩ := hs.inter11_regular_triad ha hh hj hjk hki hmid hm
  have ht := (hs.curve10_final_variation quad10_closed ha hj hjk hki hmid hm).1
  obtain ⟨hz,_,_,_⟩ := hs.anchor11_domain ha hh hj hjk hki hmid hm
  have hx := hs.ordered ha (hj.trans hjk) hki
  have hy := hs.ordered ha hj hjk
  refine ⟨⟨by linarith only [hl],by linarith only [hh]⟩,hn,
    v i-v k,⟨sub_pos.mpr hx,by linarith only [ht,hx']⟩,
    v k-v j,⟨sub_pos.mpr hy,by linarith only [ht,hz,hx]⟩,
    ?_,by linarith only [ht,hz],hs.hess12_failure ha hn hj hjk hki hm⟩
  have hgap := hs.triad11_narrow ha hn hj hjk hki ht hpnt
  linarith only [hgap,ht]

theorem gaussian_hess12_of_positive (ht : Hess12Positive)
    (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p) :
    (positiveMasses p).card ≤ 2 := by
  by_contra! h3
  obtain ⟨hu,_,x,hx,y,hy,_,_,hbad⟩ := gaussian_hess12_obstruction ha hp he hm h3
  exact (ht x hx y hy _ hu).not_le hbad

theorem gaussian_hess12_global (ht : Hess12Positive)
    (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 := by
  apply gaussian_hess12_of_positive ht ha hp he
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

end Selection
