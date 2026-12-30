import NearDense
import NearRise
import MaxExchange

noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {p c : Fin n → ℝ} {α h D T η : ℝ} {i j : Fin n}

theorem DenseWindow.signs (hw : DenseWindow n α h D) (hs : PriceSolution α h p c)
    (hf : AffinePricing (gaussianJ p c) p c (α-1) T η)
    (hij : p i < p j) :
    1 < nearRatio p c α T (p i) ∧ nearRatio p c α T (p j) < 1 := by
  have hi := hw.full hs.law hs.level i
  have hj := hw.top hs hf hij
  have hlt := hij.trans_eq hj
  let P := gaussianJ p c 0
  let β := α-1
  let K := logGap (gaussianJ p c)
  let M := gaussianM p c
  let x := priceGap β T P (p i)
  have hx : 0 < x := priceGap_pos hf.order hf.mult hi hlt
  have h0 : K 0 = 0 := logGap_zero _ (hf.pos _)
  have hc (t : ℝ) (ht : t ∈ Ioo 0 x) : β*(M t)^2 < deriv M t := by
    apply hw.curve hs i
    rw [← hf.price_diff hi]
    exact ht
  obtain ⟨hl,hr⟩ := near_rise hf.order hx h0 (fun t => gaussianLogGap_deriv hs.law c t)
    (gaussianM_smooth hs.law c).1 hc
  have ht : 0 < T*P^β := mul_pos hf.mult (rpow_pos_of_pos (hf.pos _) _)
  have he : gapSecant K β x = 1/(T*P^β) := (hf.stationary i hi).secant hf.order hf.mult hlt
  rw [he] at hl hr
  constructor
  · rw [div_lt_iff₀ ht,mul_comm,mul_assoc] at hr
    exact hr
  rw [hj]
  change T*(P^β*splitSlope K M β (priceGap β T P P)) < 1
  simp only [splitSlope,priceGap,sub_self,mul_zero,h0,exp_zero,mul_one]
  rw [← mul_assoc,mul_comm]
  exact (lt_div_iff₀ ht).mp hl

theorem DenseWindow.two (hw : DenseWindow n α h D) (hs : PriceSolution α h p c) :
    (positiveMasses p).card ≤ 2 := by
  obtain ⟨T,η,hf⟩ := hs.affine hw.order
  let P := gaussianJ p c 0
  have he : ((positiveMasses p).erase P).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx',hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨hy',hy⟩ := Finset.mem_erase.mp hy
    obtain ⟨i,_,rfl⟩ := mem_positiveMasses.mp hx
    obtain ⟨j,_,rfl⟩ := mem_positiveMasses.mp hy
    rcases lt_trichotomy (p i) (p j) with h|h|h
    · exact (hy' (hw.top hs hf h)).elim
    · exact h
    exact (hx' (hw.top hs hf h)).elim
  obtain ⟨k,hk,hk'⟩ := hs.top
  have hmem : P ∈ positiveMasses p := mem_positiveMasses.mpr
    ⟨k,hk,(hs.mass k hk).trans (congrArg (gaussianJ p c) hk')⟩
  rw [Finset.card_erase_of_mem hmem] at he
  omega

variable [NeZero n]

theorem DenseWindow.min_single (hw : DenseWindow n α h D) (hs : PriceSolution α h p c)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p)
    (hij : p i < p j) : ¬MassRepeated p (p j) := by
  intro hr
  obtain ⟨T,η,hf⟩ := hs.affine hw.order
  have hi := hw.full hs.law hs.level i
  exact (hw.signs hs hf hij).2.not_le (hs.near_repeat hw.order hf hm (hi.trans hij) hi hij.ne.symm hr)

theorem DenseWindow.max_single (hw : DenseWindow n α h D) (hs : PriceSolution α h p c)
    (hm : IsLocalMaxOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p)
    (hij : p i < p j) : ¬MassRepeated p (p i) := by
  rintro ⟨a,b,hab,ha,hb⟩
  obtain ⟨T,η,hf⟩ := hs.affine hw.order
  have hi := hw.full hs.law hs.level a
  have hj := ha.trans_lt hij
  have hl := (hw.signs hs hf hj).1
  rw [hs.near_ratio_eq hf hi] at hl
  exact hl.not_le (gaussian_max_exchange hs hw.order hi hf hab (ha.trans hb.symm) hj hm)

end Selection
