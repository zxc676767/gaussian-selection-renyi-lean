import PathDiagonal
import NearExtremaCross

/-! Exchange at either repeated extreme and sharp signs at the three roots. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {p c : Fin n → ℝ} {α h T η : ℝ} {i j k : Fin n}

theorem PriceSolution.near_exchange [NeZero n] (hs : PriceSolution α h p c) (ha : 1 < α)
    (hi : 0 < p i) (hij : i ≠ j) (he : p i = p j) (hk : 0 < p k) (hki : p i ≠ p k)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p)
    (hc : ∀ l ∈ positiveSupport p, c l = η + T*(p l)^(α-1)) :
    1 ≤ T*((α-1)*(p i)^(α-1-1) * deriv (gaussianJ p c) (c i)) := by
  have hj : 0 < p j := he ▸ hi
  have hi' := mem_positiveSupport.mpr hi
  have hj' := mem_positiveSupport.mpr hj
  have hcij : c j = c i := by rw [hc j hj', hc i hi', he]
  let d : Fin n → ℝ := fun l => (if l = i then 1 else 0) - (if l = j then 1 else 0)
  have hd : ∑ l, d l = 0 := by simp [d, Finset.sum_sub_distrib]
  have hd' : ∑ l, (p l)^(α-1) * d l = 0 := by
    simp [d, mul_sub, Finset.sum_sub_distrib, mul_ite, he]
  have hz : ∀ l, p l = 0 → d l = 0 := by
    intro l hl
    have hn : l ≠ i := by rintro rfl; exact hi.ne' hl
    have hn' : l ≠ j := by rintro rfl; exact hj.ne' hl
    simp [d, hn, hn']
  have h := hs.tangent_min ha hi hk hki hm hc hd hd' hz
  have hsq (l : Fin n) : d l ^ 2 =
      (if l = i then (1:ℝ) else 0) + (if l = j then 1 else 0) := by
    by_cases hli : l = i
    · subst l
      simp [d, hij]
    by_cases hlj : l = j <;> simp [d, hli, hlj, hij.symm]
  unfold diagonalTest at h
  simp only [hsq, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', if_pos hi', if_pos hj', hcij, ← he] at h
  have hle : 1 / deriv (gaussianJ p c) (c i) ≤ T*(α-1)*(p i)^(α-1-1) := by
    linarith
  linarith [(div_le_iff₀ (gaussianJ_deriv_pos hs.law c (c i))).mp hle]

def nearRatio (p c : Fin n → ℝ) (α T a : ℝ) : ℝ :=
  let J := gaussianJ p c
  T * ((J 0)^(α-1) * splitSlope (logGap J) (gaussianM p c) (α-1)
       (priceGap (α-1) T (J 0) a))

theorem PriceSolution.near_ratio_eq (hs : PriceSolution α h p c)
    (hf : AffinePricing (gaussianJ p c) p c (α-1) T η) (hi : 0 < p i) :
    nearRatio p c α T (p i) =
      T*((α-1)*(p i)^(α-1-1) * deriv (gaussianJ p c) (c i)) := by
  let β := α-1
  let P := gaussianJ p c 0
  let x := priceGap β T P (p i)
  let K := logGap (gaussianJ p c)
  let M := gaussianM p c
  have hP : 0 < P := hf.pos 0
  have he : (p i)^β = P^β * exp (-β*K x) := by
    calc
      _ = (P * exp (-K x))^β := congrArg (fun u : ℝ => u^β) (hf.stationary i hi).2.2
      _ = _ := by
        rw [mul_rpow hP.le (exp_pos _).le,← exp_mul]
        ring_nf
  have hm : M x = deriv (gaussianJ p c) (c i) / (p i) := by
    have hx : x = -c i := hf.price_diff hi
    rw [hx]
    unfold M gaussianM
    rw [neg_neg,← hs.mass i hi]
  change T*(P^β*(β*M x*exp (-β*K x))) =
    T*(β*(p i)^(β-1)*deriv (gaussianJ p c) (c i))
  rw [show P^β*(β*M x*exp (-β*K x)) = β*M x*(P^β*exp (-β*K x)) by ring,
    ← he,hm,rpow_sub_one hi.ne' β]
  ring

theorem PriceSolution.near_repeat [NeZero n] (hs : PriceSolution α h p c) (ha : 1 < α)
    (hf : AffinePricing (gaussianJ p c) p c (α-1) T η)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p)
    {a : ℝ} (h0 : 0 < a) (hk : 0 < p k) (hne : a ≠ p k) (hr : MassRepeated p a) :
    1 ≤ nearRatio p c α T a := by
  obtain ⟨i,j,hij,rfl,hj⟩ := hr
  rw [hs.near_ratio_eq hf h0]
  exact hs.near_exchange ha h0 hij hj.symm hk hne hm
    (fun l hl => (hf.price l (mem_positiveSupport.mp hl)).2.2)

theorem PriceSolution.near_top (hs : PriceSolution α h p c) (ha : 1 < α)
    (hr : NearExtremaRange α (positiveSupport p).card)
    (hf : AffinePricing (gaussianJ p c) p c (α-1) T η)
    (hi : 0 < p i) (hiP : p i < gaussianJ p c 0)
    (hle : 1 ≤ nearRatio p c α T (p i)) :
    nearRatio p c α T (gaussianJ p c 0) < 1 := by
  let P := gaussianJ p c 0
  let β := α-1
  let K := logGap (gaussianJ p c)
  let M := gaussianM p c
  let x := priceGap β T P (p i)
  have hx : 0 < x := priceGap_pos hf.order hf.mult hi hiP
  have ht : 0 < T*P^β := mul_pos hf.mult (rpow_pos_of_pos (hf.pos _) _)
  have hl : 1/(T*P^β) ≤ splitSlope K M β x := by
    rw [div_le_iff₀ ht,mul_comm,mul_assoc]
    exact hle
  have hz := (mul_nonneg hx.le (sub_nonneg.mpr hl)).trans_eq
    ((hf.stationary i hi).split_identity hf.order hf.mult hiP M)
  have hu := hs.near_above ha hr hx hz
  rw [(hf.stationary i hi).secant hf.order hf.mult hiP] at hu
  change T*(P^β*splitSlope K M β (priceGap β T P P)) < 1
  have hzero : K 0 = 0 := logGap_zero _ (hf.pos _)
  simp only [splitSlope,priceGap,sub_self,mul_zero,hzero,exp_zero,mul_one]
  rw [← mul_assoc,mul_comm]
  exact (lt_div_iff₀ ht).mp hu

theorem PriceSolution.near_pair (hs : PriceSolution α h p c) (ha : 1 < α)
    (hr : NearExtremaRange α (positiveSupport p).card)
    (hf : AffinePricing (gaussianJ p c) p c (α-1) T η)
    (hi : 0 < p i) (hij : p i < p j) (hjP : p j < gaussianJ p c 0) :
    nearRatio p c α T (p i) < 1 ∧ 1 < nearRatio p c α T (p j) ∧
      nearRatio p c α T (gaussianJ p c 0) < 1 := by
  let P := gaussianJ p c 0
  let β := α-1
  have hj := hi.trans hij
  have ht : 0 < T*P^β := mul_pos hf.mult (rpow_pos_of_pos (hf.pos _) _)
  have hx := priceGap_pos hf.order hf.mult hj hjP
  have hy := priceGap_pos hf.order hf.mult hi (hij.trans hjP)
  have he := ((hf.stationary j hj).secant hf.order hf.mult hjP).trans
    ((hf.stationary i hi).secant hf.order hf.mult (hij.trans hjP)).symm
  obtain ⟨h1,h2⟩ := single_secant_pair
    (fun t _ => gaussianLogGap_deriv hs.law c t)
    (fun t _ => ((gaussianM_smooth hs.law c).1 t).hasDerivAt)
    (hs.near_critical ha hr) hf.order hx (priceGap_strict hf.order hf.mult P hi hij) he
  rw [← (hf.stationary j hj).split_identity hf.order hf.mult hjP] at h1
  rw [← (hf.stationary i hi).split_identity hf.order hf.mult (hij.trans hjP)] at h2
  have hmid : 1 < nearRatio p c α T (p j) := by
    have h := sub_pos.mp (pos_of_mul_pos_right h1 hx.le)
    rw [div_lt_iff₀ ht,mul_comm,mul_assoc] at h
    exact h
  refine ⟨?_,hmid,hs.near_top ha hr hf hj hjP hmid.le⟩
  have hl := sub_neg.mp (neg_of_mul_neg_right h2 hy.le)
  rw [lt_div_iff₀ ht,mul_comm,mul_assoc] at hl
  exact hl

end Selection
