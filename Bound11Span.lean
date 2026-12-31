import Bound11Entropy
import EdgeRate
import Rank8Phase

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open Finset SharpGap
variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

theorem bound11_pair (hp : Law p) (ha : 1 < α) {i k : Fin n} (hi : 0 < p i)
    (hk : 0 < p k) :
    (√(p i) - √(p k))^2 ≤ 2 * (log (positiveSupport p).card - entropy α p) := by
  let r := √(((positiveSupport p).card : ℝ)⁻¹)
  let f := fun j => (√(p j)-r)^2
  have hn (l) (_ : l ∈ positiveSupport p) : 0 ≤ f l := sq_nonneg _
  have h := bound11_hellinger hp ha
  by_cases hne : i = k
  · rw [hne,sub_self]
    have hh := entropy_le_log_support hp ha
    nlinarith only [hh]
  have hu : ({i,k} : Finset (Fin n)) ⊆ positiveSupport p := by
    simp [Finset.insert_subset_iff,mem_positiveSupport,hi,hk]
  have hw : f i + f k ≤ log (positiveSupport p).card - entropy α p := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hu (fun l hl _ => hn l hl)
    rw [Finset.sum_insert (by simpa using hne),Finset.sum_singleton] at hh
    exact hh.trans h
  unfold f at hw
  nlinarith only [hw,sq_nonneg (√(p i)+√(p k)-2*r)]

def bound11Floor (α : ℝ) := log 3 - (triadOrder - α)^2 / 96

theorem bound11_ratiolog {x y : ℝ} (ha : 1 < α) (ht : α < triadOrder)
    (hy : 0 < y) (hx : 1/3 ≤ x)
    (hd : (√x-√y)^2 ≤ 2*((triadOrder-α)^2/96)) :
    log (x/y) ≤ 9/16*(triadOrder-α) := by
  have hx' : 4/7 ≤ √x := by
    rw [Real.le_sqrt (by norm_num) (by linarith only [hx])]
    linarith only [hx]
  have hd' : √x-√y ≤ 7/48*(triadOrder-α) := by
    by_contra! hh
    have hh' := pow_le_pow_left₀ (by linarith only [ht] : 0 ≤ 7/48*(triadOrder-α)) hh.le 2
    nlinarith only [hh',hd,sq_pos_of_pos (sub_pos.mpr ht)]
  have hy' : 8/15 ≤ √y := by linarith only [hx',hd',triad_interval.2,ha]
  have hy0 := sqrt_pos.mpr hy
  have hx0 : 0 < √x := by linarith only [hx']
  have hq : √x/√y ≤ 9/32*(triadOrder-α)+1 := by
    rw [div_le_iff₀ hy0]
    linarith only [hd',mul_le_mul_of_nonneg_right hy' (sub_nonneg.mpr ht.le),ht]
  rw [show x/y = (√x/√y)^2 by rw [div_pow,sq_sqrt (by linarith only [hx] : 0 ≤ x),sq_sqrt hy.le],Real.log_pow]
  norm_num
  linarith only [hq,log_le_sub_one_of_pos (div_pos hx0 hy0)]

theorem bound11_almost (ha : 1 < α) (ht : α < triadOrder) :
    log 2 < bound11Floor α := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2/3)
  rw [log_div (by norm_num) (by norm_num)] at h
  unfold bound11Floor
  have hu : triadOrder-α ≤ 1/4 := by linarith only [ha,triad_interval.2]
  linarith only [h,pow_le_pow_left₀ (sub_nonneg.mpr ht.le) hu 2]

theorem PriceSolution.bound11_span (hs : PriceSolution α h p v) (ha : 1 < α)
    (ht : α < triadOrder) (hh : bound11Floor α ≤ h) (hn : (positiveSupport p).card = 3)
    {i k : Fin n} (hk : 0 < p k) (hl : p k < p i) :
    2*(v i-v k) ≤ triadOrder-α := by
  obtain ⟨l,hl',he⟩ := hs.top
  obtain ⟨_,_,_,hv⟩ := hs.price
  have hm (j) (hj : j ∈ positiveSupport p) : p j ≤ p l := by
    exact le_of_not_gt fun h' =>
      (hs.ordered ha hl' h').not_le ((hv j (mem_positiveSupport.mp hj)).1.trans_eq he.symm)
  have hu : 1/3 ≤ p l := by
    have h1 := Finset.sum_le_sum hm
    rw [sum_positiveSupport hs.law,Finset.sum_const,hn,nsmul_eq_mul] at h1
    norm_num at h1
    linarith only [h1]
  have h1 := bound11_pair hs.law ha hl' hk
  rw [hn,hs.level,Nat.cast_ofNat] at h1
  unfold bound11Floor at hh
  have hlog := bound11_ratiolog ha ht hk hu (h1.trans (by linarith only [hh]))
  have h2 := (hv i (hk.trans hl)).1
  have hx : 0 < -v k := neg_pos.mpr ((hs.ordered ha hk hl).trans_le h2)
  have hlg : logGap (gaussianJ p v) (-v k) = log (p l / p k) := by
    rw [logGap,neg_neg,hs.mass l hl',hs.mass k hk,he]
  have hr := (edge_rate hs (mem_positiveSupport.mpr hl') (mem_positiveSupport.mpr hk)
    he (neg_neg _).symm hx hlg).1
  linarith only [h2,hlog,hr]

end Selection
