import Full10Main
import Curve10RefWindow

/-! Localization of all possible curvature failures under the
single-power ray test. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

def Curve10Interior (u c : Fin n → ℝ) (β a : ℝ) : Prop :=
  let M := gaussianM u c
  let J := gaussianJ u c
  ∃ s ∈ Ioo (15/4) a, s < 48 ∧ 5 < M s ∧ M s < 24 ∧ M s-s < 5/4 ∧
    5/14 ≤ deriv M s ∧ 0 < deriv (deriv M) s ∧ regMargin M β s ≤ 0 ∧
    J (-s)*(((M s)^2-deriv M s)*((M s)^2-2*deriv M s) +
      (β*(M s)^2-deriv M s)^2) < M s*shortThirdCap u c (-s)

theorem curve10_final_cap {m d z β : ℝ} (hb : 1/70 < β) (hm : 5 < m)
    (he : 2*d^2+(β*m^2-d)^2-m*z ≤ 0) (hd : 6 ≤ m → z ≤ 1.8) : m < 24 := by
  by_contra! h
  have hp : 0 < m := by linarith only [hm]
  have h1 := mul_le_mul_of_nonneg_left (hd (by linarith only [h])) hp.le
  have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/70) hb.le 2
  have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 24) h 3
  linarith only [he,h1,sq_nonneg (β*m^2-3*d),hp,
    mul_le_mul_of_nonneg_right h2 (pow_nonneg hp.le 4),
    mul_le_mul_of_nonneg_right h3 hp.le]

theorem PriceSolution.curve10_final_interior (hs : PriceSolution α h u c)
    (ht : Slide10Test) (hb : 1/70 < α-1)
    (hf : regFailure u c (α-1) (-c j)) :
    5 < gaussianM u c (-c j) ∧ gaussianM u c (-c j)-(-c j) < 5/4 ∧
      Curve10Interior u c (α-1) (-c j) := by
  obtain ⟨s,hsi,hfail,hcap⟩ := hf
  obtain ⟨_,_,_,hv⟩ := hs.price
  have hp := gaussianM_pos hs.law c s
  have hsq := sq_nonneg ((α-1)*(gaussianM u c s)^2-deriv (gaussianM u c) s)
  unfold regMargin at hfail
  have hm : 5 < gaussianM u c s := by
    by_contra! h
    obtain ⟨ε,hε,he⟩ := low10_margin ht
    have hh := he hs.law (fun i hi => (hv i hi).1) hs.top hsi.1.le h
    linarith only [hfail,hh,hsq,mul_pos hε hp]
  have hd : gaussianM u c s-s < 5/4 := by
    by_contra! h
    have hh := gap8_five hs.law (fun i hi => (hv i hi).1) hs.top hsi.1.le hm.le h
    linarith only [hfail,hh,hsq]
  have hu := curve10_final_cap hb hm hfail (gaussianM_second_curve10 hs.law c s)
  have hl := hs.gap9_high hsi.1.le (by linarith only [hm])
  refine ⟨hm.trans (gaussianM_increasing hs.law c hsi.2),
    (gaussianM_difference hs.law c hsi.2).trans hd,s,
    ⟨by linarith only [hd,hm],hsi.2⟩,by linarith only [hu,hs.half_gap s],
    hm,hu,hd,hl,?_,hfail,hcap⟩
  apply pos_of_mul_pos_right _ hp.le
  linarith only [hfail,hsq,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/14) hl 2]

def Curve10RegularTriad (u c : Fin n → ℝ) (i j k : Fin n) : Prop :=
  let p := log (u i/u k)
  let q := log (u k/u j)
  let x := -c k
  let y := c k-c j
  (positiveSupport u).card = 3 ∧ p < 2 ∧ x < 16/9 ∧ q < 16 ∧ y < 8 ∧
    exp (3*q/4) ≤ 1+y/x*(2+q) ∧ (q < 9 ∨ x < 0.1)

def Curve10Region (u c : Fin n → ℝ) (α : ℝ) (i j k : Fin n) : Prop :=
  let M := gaussianM u c
  let N := (positiveSupport u).card
  α ≤ 1.25 →
    (α-1)*(M 0)^2 < 1-1/(N : ℝ) ∧
    ((α < 1.1 ∧ 5 < M (-c j) ∧ M (-c j)-(-c j) < 5/4 ∧
        Curve10Interior u c (α-1) (-c j)) ∨
      (1/37 < α-1 ∧ Curve10RegularTriad u c i j k))

variable [NeZero n]

theorem PriceSolution.curve10_final_region (hs : PriceSolution α h u c)
    (ht : Slide10Test) (ha : 1 < α) (hb : 1/70 < α-1)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (htop : c i = 0)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    Curve10Region u c α i j k := by
  intro hu
  obtain ⟨h0,hhi,_⟩ := hs.reg_face ha hu hj hjk hki hm hmin
  refine ⟨h0,?_⟩
  rcases hs.reg_obstruction ha hu hj hjk hki hm hmin with h|h
  · obtain ⟨h5,hd,he⟩ := hs.curve10_final_interior ht hb h
    refine Or.inl ⟨?_,h5,hd,he⟩
    by_contra! h1
    rcases (hhi h1).2.2.2 with h2|h2
    · exact h5.not_le h2.le
    exact hd.not_le h2.le
  refine Or.inr ⟨?_,h⟩
  by_contra! h37
  have hgap := (hs.short9_triad ha h37 hj hjk hki htop h.1).1
  linarith only [hgap,h.2.1,h.2.2.2.1]

theorem gaussian_curve10_final_mid_two (ht : Slide10Test)
    (hl : 1.1 ≤ α) (hu : α ≤ 1.25)
    (hp : Law u) (he : entropy α u = h)
    (hn : 4 ≤ (positiveSupport u).card ∨ log 3 ≤ h)
    (hm : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    (positiveMasses u).card ≤ 2 := by
  have ha : 1 < α := by linarith only [hl]
  obtain ⟨v,hs⟩ := curve10_face_solution ha hp he hm
  by_contra! h3
  obtain ⟨i,j,k,hj,hjk,hki,hmid⟩ := (hs.full10_min_shape ha (hs.full10_window ht) hm).labels h3
  have hb : 1/70 < α-1 := by linarith only [hl]
  have htop : v i = 0 := by
    obtain ⟨l,hl',hl0⟩ := hs.top
    by_cases e : l = i
    · exact e ▸ hl0
    have hlt : u l < u i := by
      by_cases e' : l = j
      · exact e'.symm ▸ hjk.trans hki
      exact (hmid l hl' e e').trans_lt hki
    obtain ⟨_,_,_,hv⟩ := hs.price
    linarith only [hl0,hs.ordered ha hl' hlt,(hv i (hj.trans (hjk.trans hki))).1]
  have hr := hs.curve10_final_region ht ha hb hj hjk hki hmid htop hm hu
  rcases hr.2 with h|⟨_,hwin⟩
  · exact h.1.not_le hl
  have hN : (positiveSupport u).card = 3 := hwin.1
  have hlow := hn.resolve_left (by omega)
  have hh : log (positiveSupport u).card ≤ entropy α u := by
    rw [he,hN]
    simpa only [Nat.cast_ofNat] using hlow
  have huni := (entropy_eq_log_support_iff hp ha).mp (le_antisymm (entropy_le_log_support hp ha) hh)
  exact hjk.ne ((huni _ (mem_positiveSupport.mpr hj)).trans
    (huni _ (mem_positiveSupport.mpr (hj.trans hjk))).symm)

end Selection
