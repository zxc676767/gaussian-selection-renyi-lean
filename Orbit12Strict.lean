import Orbit12Price
import Orbit12Inner

/-! Equal-width comparison for different support sizes. A smaller law
can be placed off a smallest label. Its maximum is strictly smaller
than that of the larger lower-face extremizer. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {α h E : ℝ} {p q c : Fin n → ℝ} {i j : Fin n}

theorem Orbit12Inner.middle (T : Orbit12Inner q i j E)
    (hp : Law p) (hq : Law q) (hz : p j = 0)
    (hs : ∀ k, 0 < p k → 0 < q k) (hm : ∀ k, p k ≤ p i) : E < p i := by
  by_contra! h
  have ht : ∑ k, p k < ∑ k, q k := by
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j,Finset.mem_univ _,hz.trans_lt T.pos⟩
    rcases (hp.1 k).eq_or_lt with h0|hk
    · exact h0.symm.trans_le (hq.1 k)
    by_cases hi : k = i
    · subst k;exact h.trans T.upper
    have hj : k ≠ j := fun e => hk.ne' ((congrArg p e).trans hz)
    exact ((hm k).trans h).trans_eq (T.center k (hs k hk) hi hj).symm
  rw [hp.2,hq.2] at ht
  exact lt_irrefl _ ht

variable [NeZero n]

theorem PriceSolution.strict12 (hc : PriceSolution α h q c)
    (hp : Law p) (hs : ∀ k, 0 < p k → 0 < q k) (hne : p ≠ q)
    (hw : gaussianWidth p = gaussianWidth q) :
    ∑ k, p k * c k < ∑ k, q k * c k := by
  let r := ((1:ℝ)/2) • p + ((1:ℝ)/2) • q
  have h0 := half_pos (zero_lt_one : (0:ℝ) < 1)
  have hr : Law r := (gaussianWidth_strictConcave n).1 hp hc.law h0.le h0.le (by norm_num)
  have hrs : ∀ k, 0 < r k → 0 < q k := by
    intro k hk
    by_contra! h
    have hq := le_antisymm h (hc.law.1 k)
    have hp' := le_antisymm (le_of_not_gt (mt (hs k) (not_lt.mpr h))) (hp.1 k)
    simp [r,hq,hp'] at hk
  have hs' := hc.bound12 hr hrs
  have ht := (gaussianWidth_strictConcave n).2 hp hc.law hne h0 h0 (by norm_num)
  rw [hw,smul_eq_mul] at ht
  have hsum : ∑ k, r k*c k = (1:ℝ)/2*(∑ k, p k*c k) + (1:ℝ)/2*(∑ k, q k*c k) := by
    simp only [r,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      Finset.sum_add_distrib,Finset.mul_sum]
  rw [hsum] at hs'
  unfold r at hs'
  linarith only [ht,hs']

theorem Orbit12Inner.top (T : Orbit12Inner q i j E)
    (ha : 1 < α) (hc : PriceSolution α h q c) (hp : Law p) (hz : p j = 0)
    (hs : ∀ k, 0 < p k → 0 < q k) (hw : gaussianWidth p = gaussianWidth q) :
    p i < q i := by
  have hne : p ≠ q := fun e => T.pos.ne' ((congrFun e j).symm.trans hz)
  have hstrict := hc.strict12 hp hs hne hw
  obtain ⟨a,b,ha0,hprice⟩ := hc.price
  let B := b+a*E^(α-1)
  have hE := T.pos.trans_le T.lower
  have hi := hE.trans_le T.upper
  have hi' : B ≤ c i := by
    rw [(hprice i hi).2]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (rpow_le_rpow hE.le T.upper (sub_nonneg.mpr ha.le)) ha0.le)
  have hj' : c j ≤ B := by
    rw [(hprice j T.pos).2]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (rpow_le_rpow T.pos.le T.lower (sub_nonneg.mpr ha.le)) ha0.le)
  by_contra! hn
  have hsum : ∑ k, q k*(c k-B) ≤ ∑ k, p k*(c k-B) := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hki : k = i
    · subst k
      exact mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hi')
    by_cases hkj : k = j
    · subst k
      rw [hz,zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos T.pos.le (sub_nonpos.mpr hj')
    rcases (hc.law.1 k).eq_or_lt with h|h
    · have h0 := le_antisymm (le_of_not_gt (mt (hs k) (not_lt.mpr h.ge))) (hp.1 k)
      rw [h0,←h]
    rw [(hprice k h).2,T.center k h hki hkj,show b+a*E^(α-1) = B from rfl,
      sub_self,mul_zero,mul_zero]
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hp.2,hc.law.2] at hsum
  linarith only [hstrict,hsum]

end Selection
