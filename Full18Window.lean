import NearClassification
import Grow18Renyi

/-! A version of the curvature criterion with an atom bound on the
tested law. No assumption about all laws on its entropy fiber is used. -/
noncomputable section
open Real Set
namespace Selection

structure Full18Window {n : ℕ} (p : Fin n → ℝ) (α D : ℝ) : Prop where
  order : 1 < α
  scale : (α-1)*(2+(8/3)*log (2*(n:ℝ))+2*D) ≤ 1/10
  atom : ∀ i, exp (-D) ≤ p i

variable {n : ℕ} {p c : Fin n → ℝ} {α h D T η : ℝ} {i j : Fin n}

theorem Full18Window.full (hw : Full18Window p α D) (i : Fin n) : 0 < p i :=
  (exp_pos _).trans_le (hw.atom i)

theorem Full18Window.curve (hw : Full18Window p α D) (hs : PriceSolution α h p c)
    (i : Fin n) {t : ℝ} (ht : t ∈ Ioo 0 (-c i)) :
    (α-1)*(gaussianM p c t)^2 < deriv (gaussianM p c) t := by
  have hb := sub_pos.mpr hw.order
  have hw' := profile_square_growth hs.law ht.1 (show (0:ℝ) < 1 by norm_num)
    (fun s _ => gaussianM_deriv_lt_one hs.law c s)
  have hmo : StrictMono (logGap (gaussianJ p c)) := by
    apply strictMono_of_deriv_pos
    intro s
    rw [(gaussianLogGap_deriv hs.law c s).deriv]
    exact gaussianM_pos hs.law c _
  have hg := hmo ht.2
  have hpos : (0:ℝ) < (positiveSupport p).card := Nat.cast_pos.mpr (support_pos hs.law)
  have hn : (positiveSupport p).card ≤ n := by simpa using (positiveSupport p).card_le_univ
  have hl := log_le_log (show 0 < 2*((positiveSupport p).card:ℝ) by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn : ((positiveSupport p).card:ℝ) ≤ n)
      (by norm_num : (0:ℝ) ≤ 2))
  obtain ⟨l,hp0,hl0⟩ := hs.top
  have hP : p l = gaussianJ p c 0 := by rw [← hl0]; exact hs.mass l hp0
  have hi := hw.full i
  have hi' := log_le_log (exp_pos _) (hw.atom i)
  rw [log_exp] at hi'
  have he : logGap (gaussianJ p c) (-c i) ≤ D := by
    rw [logGap,neg_neg,← hP,← hs.mass i hi,log_div hp0.ne' hi.ne']
    linarith only [hi',log_nonpos hp0.le (law_le_one hs.law l)]
  refine lt_of_lt_of_le ?_ (hs.near_curvature ht.1.le)
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left
    (by linarith only [hs.near_endpoint,hl,hg,he,hw']) hb) hw.scale

theorem Full18Window.top (hw : Full18Window p α D) (hs : PriceSolution α h p c)
    (hf : AffinePricing (gaussianJ p c) p c (α-1) T η)
    (hij : p i < p j) : p j = gaussianJ p c 0 := by
  have hpos := hw.full
  have hj := (hf.stationary j (hpos j)).2.1
  by_contra he
  have hj' := hj.lt_of_ne he
  have hx := priceGap_pos hf.order hf.mult (hpos j) hj'
  have hxy := priceGap_strict hf.order hf.mult (gaussianJ p c 0) (hpos i) hij
  have hsec := ((hf.stationary j (hpos j)).secant hf.order hf.mult hj').trans
    ((hf.stationary i (hpos i)).secant hf.order hf.mult (hij.trans hj')).symm
  obtain ⟨t,ht,hz⟩ := localCut_zero (fun s _ => gaussianLogGap_deriv hs.law c s) hx hxy hsec
  have ht0 := hx.trans ht.1
  have hti := ht.2.trans_eq (hf.price_diff (hpos i))
  let K := logGap (gaussianJ p c)
  let M := gaussianM p c
  have hd (s : ℝ) := secantNumerator_hasDeriv (c := deriv M)
    (gaussianLogGap_deriv hs.law c s) (((gaussianM_smooth hs.law c).1 s).hasDerivAt) (α-1)
  have hm : StrictMonoOn (secantNumerator K M (α-1)) (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s _ => (hd s).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro s hst
    rw [(hd s).deriv]
    exact mul_pos (mul_pos (mul_pos hf.order hst.1) (exp_pos _))
      (sub_pos.mpr (hw.curve hs i ⟨hst.1,hst.2.trans hti⟩))
  have h := hm (left_mem_Icc.mpr ht0.le) (right_mem_Icc.mpr ht0.le) ht0
  have hzero : secantNumerator K M (α-1) 0 = 0 := by
    simp [secantNumerator,K,logGap_zero _ (hf.pos _)]
  exact h.ne (hzero.trans hz.symm)

theorem Full18Window.signs (hw : Full18Window p α D) (hs : PriceSolution α h p c)
    (hf : AffinePricing (gaussianJ p c) p c (α-1) T η)
    (hij : p i < p j) :
    1 < nearRatio p c α T (p i) ∧ nearRatio p c α T (p j) < 1 := by
  have hi := hw.full i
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

theorem Full18Window.two (hw : Full18Window p α D) (hs : PriceSolution α h p c) :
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

theorem Full18Window.min_single (hw : Full18Window p α D) (hs : PriceSolution α h p c)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p)
    (hij : p i < p j) : ¬MassRepeated p (p j) := by
  intro hr
  obtain ⟨T,η,hf⟩ := hs.affine hw.order
  have hi := hw.full i
  exact (hw.signs hs hf hij).2.not_le (hs.near_repeat hw.order hf hm (hi.trans hij) hi hij.ne.symm hr)

theorem Full18Window.min_shape (hw : Full18Window p α D) (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 ∧ ∀ i j, p i < p j → ¬MassRepeated p (p j) := by
  obtain ⟨c,hs⟩ := min_solution hw.order hp he hm
  have hl : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  exact ⟨hw.two hs,fun _ _ h => hw.min_single hs hl h⟩

end Selection
