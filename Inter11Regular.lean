import Inter11Area
import Inter11Height

noncomputable section
open Real Set Profiles
namespace Selection

/-- A positive surplus at a regular point follows from increasing slopes
and the strict inequality at the left endpoint. -/
theorem inter11_regular {f d : ℝ → ℝ} {q L W t : ℝ}
    (hf : ∀ t ∈ Icc 0 q, HasDerivAt f (d t) t)
    (h0 : f 0 < L) (hW : 1 ≤ W) (ht : t ∈ Icc 0 q) (htL : L ≤ f t)
    (hd : MonotoneOn d (Icc 0 t)) :
    0 < d t ∧ ∀ u ∈ Icc 0 t, f u ≤ L → d u ≤ W * d t := by
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun he => h0.not_le (he.symm ▸ htL))
  have hsub : Icc 0 t ⊆ Icc 0 q := Icc_subset_Icc_right ht.2
  obtain ⟨w,hw,he⟩ := exists_hasDerivAt_eq_slope f d ht0
    (fun u hu => (hf _ (hsub hu)).continuousAt.continuousWithinAt)
    (fun u hu => hf _ (hsub (Ioo_subset_Icc_self hu)))
  have hw0 : 0 < d w := by
    rw [he]; exact div_pos (sub_pos.mpr (h0.trans_le htL)) (sub_pos.mpr ht0)
  have hpos := hw0.trans_le (hd (Ioo_subset_Icc_self hw) (right_mem_Icc.mpr ht0.le) hw.2.le)
  exact ⟨hpos,fun u hu _ => (hd hu (right_mem_Icc.mpr ht0.le) hu.2).trans
    (le_mul_of_one_le_left hpos.le hW)⟩

theorem inter11_high_rate {β N r m : ℝ} (hN : 1 ≤ N) (hm : 0 < m)
    (he : 1 ≤ β*m^2) (hd : r < 1-1/N) :
    β < N*(β-r/m^2) := by
  have hnp := zero_lt_one.trans_le hN
  have hd1 := (div_lt_iff₀ hnp).mp (lt_sub_comm.mp hd)
  apply lt_of_mul_lt_mul_right _ (sq_nonneg m)
  rw [mul_assoc N,sub_mul,div_mul_cancel₀ _ (sq_pos_of_pos hm).ne']
  linarith only [hd1,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hN)]

theorem inter11_cross_compare {f g d : ℝ → ℝ} {β N q t L : ℝ}
    (hb : 0 < β) (hN : 1 ≤ N)
    (hf : ∀ t ∈ Icc 0 q, HasDerivAt f (d t) t)
    (hd : ∀ s, d s = f s * g s)
    (hp : ∀ t ∈ Icc 0 q, 0 < f t)
    (hg : ∀ t ∈ Icc 0 q, g t ≤ β)
    (h0 : f 0 < L) (ht : t ∈ Icc 0 q) (htL : L ≤ f t)
    (hw : MonotoneOn d (Icc 0 t) ∨ β < N*g t) :
    0 < d t ∧ ∀ u ∈ Icc 0 t, f u ≤ L → d u ≤ N * d t := by
  rcases hw with h|h
  · exact inter11_regular hf h0 hN ht htL h
  have ht0 := hp _ ht
  have hgt : 0 < g t := pos_of_mul_pos_right (hb.trans h) (zero_le_one.trans hN)
  refine ⟨(mul_pos ht0 hgt).trans_eq (hd t).symm,?_⟩
  intro u hu hL
  rw [hd u,hd t,mul_left_comm N]
  exact (mul_le_mul_of_nonneg_left ((hg u ⟨hu.1,hu.2.trans ht.2⟩).trans h.le)
    (hp u ⟨hu.1,hu.2.trans ht.2⟩).le).trans
    (mul_le_mul_of_nonneg_right (hL.trans htL) (hb.trans h).le)

variable {n : ℕ} {u c : Fin n → ℝ} {α h : ℝ}

theorem PriceSolution.inter11_regular_sign (hs : PriceSolution α h u c)
    {v : ℝ} (hv : gaussianM u c v ≤ 5 ∨ 5/4 ≤ gaussianM u c v-v)
    {s : ℝ} (h0 : 0 ≤ s) (hs' : s ≤ v) :
    gaussianM u c s * deriv (deriv (gaussianM u c)) s < 2*(deriv (gaussianM u c) s)^2 := by
  obtain ⟨_,_,_,hw⟩ := hs.price
  rcases le_or_gt (gaussianM u c s) 5 with hl|hm
  · obtain ⟨ε,hε,he⟩ := low10_margin quad10_closed
    have h1 := he hs.law (fun i hi => (hw i hi).1) hs.top h0 hl
    linarith only [h1,mul_pos hε (gaussianM_pos hs.law c s)]
  have ht := hv.resolve_left (hm.trans_le ((gaussianM_increasing hs.law c).monotone hs')).not_le
  have hh := gap8_five hs.law (fun i hi => (hw i hi).1) hs.top h0 hm.le
    (ht.trans ((gaussianM_difference hs.law c).antitone hs'))
  linarith only [hh]

theorem PriceSolution.inter11_regular_front (hs : PriceSolution α h u c)
    {x y p q : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hl : logGap (gaussianJ u c) x = p)
    (hr : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q)
    (hp : 9/8*x ≤ p) (hp' : p ≤ 0.57) :
    ConvexOn ℝ (Icc (-p) 0) (scoreCurve u c (α-1) x (backMap u c x)) := by
  have hq : 0 < q := (sub_pos.mpr ((backMap_strict hs.law c)
    (lt_add_of_pos_right x hy))).trans_eq hr
  let M := gaussianM u c
  let a := backMap u c x
  have hsub : Icc (-p) 0 ⊆ Icc (-p) q := Icc_subset_Icc_right hq.le
  have hd (t : ℝ) (ht : t ∈ Icc (-p) 0) :=
    profile_chain hs.law c a t (backMap_deriv hs.law c hx hy hl hr t (hsub ht))
  have hreg : M x ≤ 5 ∨ 5/4 ≤ M x-x := by
    by_cases h : M x ≤ 5
    · exact Or.inl h
    exact Or.inr (by linarith only [hp,hp',h])
  apply Profiles.chordProfile_convex (N := fun t => M (a t))
    (C := fun t => deriv M (a t)) (β := α-1) (gaussianM_pos hs.law c x)
    (fun _ _ => gaussianM_pos hs.law c _) (fun t ht => (hd t ht).1)
  intro t ht
  have h := profile_back_range hs.law hx hy hl hr t (hsub ht)
  exact ⟨_,(hd t ht).2,(hs.inter11_regular_sign hreg h.1.1 (h.2 ht.2)).le⟩

theorem PriceSolution.inter11_back (hs : PriceSolution α h u c)
    {x y p q : ℝ} (_hx : 0 < x) (hy : 0 < y)
    (_hl : logGap (gaussianJ u c) x = p)
    (hr : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q)
    {t : ℝ} (ht : t ∈ Icc 0 q) :
    let a := backMap u c x
    let k := logGap (gaussianJ u c)
    a t ∈ Icc x (x+y) ∧ k (a t) = t + k x := by
  intro a k
  have hc : Continuous k :=
    continuous_iff_continuousAt.mpr fun z => (gaussianLogGap_deriv hs.law c z).continuousAt
  have h : t + k x ∈ Icc (k x) (k (x+y)) := by
    unfold k
    constructor <;> linarith only [ht.1,ht.2,hr]
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc (lt_add_of_pos_right x hy).le hc.continuousOn h
  have haw : a t = w := backMap_at hs.law c x t w he
  rw [haw]
  exact ⟨hw,he⟩

theorem PriceSolution.inter11_back_mono (hs : PriceSolution α h u c)
    {x y p q : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hl : logGap (gaussianJ u c) x = p)
    (hr : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q)
    {t : ℝ} (ht : t ∈ Icc 0 q) :
    let M := gaussianM u c
    let a := backMap u c x
    let f := scoreCurve u c (α-1) x a
    let d := fun r => f r * (α-1 - deriv M (a r) / (M (a r))^2)
    (M (a t) ≤ 5 ∨ 5/4 ≤ M (a t) - a t) → MonotoneOn d (Icc 0 t) := by
  intro M a f d hav
  let g := fun r => α-1 - deriv M (a r)/(M (a r))^2
  have hp : 0 < p := by
    have hlt := backMap_strict hs.law c hx
    rw [logGap_zero _ (gaussianJ_pos hs.law c 0),hl] at hlt
    exact hlt
  have hsub : Icc 0 t ⊆ Icc (-p) q := Icc_subset_Icc (neg_nonpos.mpr hp.le) ht.2
  have hback (r : ℝ) (h : r ∈ Icc 0 t) := backMap_deriv hs.law c hx hy hl hr r (hsub h)
  have hf (r : ℝ) (h : r ∈ Icc 0 t) : HasDerivAt f (f r*g r) r :=
    (scoreCurve_back hs.law c (α-1) x a r (hback r h)).2
  have hg (r : ℝ) (h : r ∈ Icc 0 t) := profile_rate_deriv hs.law c (α-1) a r (hback r h)
  apply StrictMonoOn.monotoneOn
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun r h => ((hf r h).mul (hg r h)).continuousAt.continuousWithinAt)
  intro r h
  have h' := interior_subset h
  have h1 := hs.inter11_back hx hy hl hr ⟨h'.1,h'.2.trans ht.2⟩
  have h2 := hs.inter11_back hx hy hl hr ht
  have hle : a r ≤ a t := by
    apply (backMap_strict hs.law c).le_iff_le.mp
    change logGap (gaussianJ u c) (a r) ≤ logGap (gaussianJ u c) (a t)
    exact h1.2.trans_le ((add_le_add_right h'.2 _).trans_eq h2.2.symm)
  have h3 := hs.inter11_regular_sign hav (hx.le.trans h1.1.1) hle
  have hm := gaussianM_pos hs.law c (a r)
  have hfp : 0 < f r :=
    div_pos (mul_pos (gaussianM_pos hs.law c x) (exp_pos _)) hm
  have hdr := (hf r h').mul (hg r h')
  apply lt_of_lt_of_eq _ hdr.deriv.symm
  change 0 < f r * g r * g r +
    f r*((2*(deriv M (a r))^2 - M (a r)*deriv (deriv M) (a r))/(M (a r))^4)
  rw [mul_assoc,← sq,← mul_add]
  exact mul_pos hfp (add_pos_of_nonneg_of_pos (sq_nonneg _)
    (div_pos (sub_pos.mpr h3) (pow_pos hm 4)))

end Selection
