import NearExtremaShape
import RegClose
import ProfilePrefix
import TriadDomination

/-! In the low-order windows, even a three-label minimum needs a
curvature obstruction. The exceptional compact alternative in the
regular-point reduction cannot occur. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

theorem NearMinimumShape.labels (hs : NearMinimumShape u) (h3 : 2 < (positiveMasses u).card) :
    ∃ i j k, 0 < u j ∧ u j < u k ∧ u k < u i ∧
      ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k := by
  have hcard : (positiveMasses u).card = 3 := le_antisymm hs.1 h3
  let f := (positiveMasses u).orderIsoOfFin hcard
  obtain ⟨i,_,hi⟩ := mem_positiveMasses.mp (f 2).2
  obtain ⟨j,hj,hj'⟩ := mem_positiveMasses.mp (f 0).2
  obtain ⟨k,_,hk⟩ := mem_positiveMasses.mp (f 1).2
  have hjk : u j < u k := by rw [hj',hk]; exact f.strictMono (by decide : (0:Fin 3) < 1)
  have hki : u k < u i := by rw [hk,hi]; exact f.strictMono (by decide : (1:Fin 3) < 2)
  obtain ⟨hsmall,hlarge⟩ := hs.2.2 j k i hj hjk hki
  refine ⟨i,j,k,hj,hjk,hki,?_⟩
  intro l hl hli hlj
  obtain ⟨r,hr⟩ := f.surjective ⟨u l,mem_positiveMasses.mpr ⟨l,hl,rfl⟩⟩
  have he : (f r).val = u l := congrArg Subtype.val hr
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with e|e|e
  · rw [e] at he
    exact (hsmall ⟨l,j,hlj,he.symm.trans hj'.symm,rfl⟩).elim
  · rw [e] at he
    exact he.symm.trans hk.symm
  rw [e] at he
  exact (hlarge ⟨l,i,hli,he.symm.trans hi.symm,rfl⟩).elim

theorem PriceSolution.near_three_gap (hs : PriceSolution α h u c)
    (ha : 1 < α) (hr : NearExtremaRange α (positiveSupport u).card)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i) (htop : c i = 0)
    (hn : (positiveSupport u).card = 3) :
    17 < log (u i / u k) + log (u k / u j) := by
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hne : i ≠ j := fun h => (hjk.trans hki).ne (congrArg u h.symm)
  obtain ⟨T,η,hf⟩ := hs.affine ha
  have hP : u i = gaussianJ u c 0 := by rw [← htop]; exact hs.mass i hi
  have hkp := hki.trans_eq hP
  have hp := priceGap_pos hf.order hf.mult hk hkp
  have hp' := priceGap_strict hf.order hf.mult (gaussianJ u c 0) hj hjk
  have he := ((hf.stationary k hk).secant hf.order hf.mult hkp).trans
    ((hf.stationary j hj).secant hf.order hf.mult (hjk.trans hkp)).symm
  obtain ⟨t,ht,hz⟩ := localCut_zero (fun t _ => gaussianLogGap_deriv hs.law c t) hp hp' he
  have ht0 := hp.trans ht.1
  have htj := ht.2.trans_eq (hf.price_diff hj)
  have hc := (hs.near_curvature ht0.le).trans_lt (hs.near_critical ha hr t ht0 hz)
  have hβ : α-1 ≤ 1/250 := by linarith only [(NearExtremaRange.bounds hs ha hr).1]
  have hm : 25 < (gaussianM u c t)^2 := by
    linarith only [hc,mul_le_mul_of_nonneg_right hβ (sq_nonneg (gaussianM u c t))]
  have hsum : c j = -(t+(-c j-t)) := by ring
  have hw := profile_square_growth hs.law ht0 (sub_pos.mpr htj)
    (profile_fisher_cap hs.law (mem_positiveSupport.mpr hi) (mem_positiveSupport.mpr hj) hne hsum)
  rw [hn] at hw
  norm_num at hw
  have h0 := triad_score_cap hs.law hn (v := c) (fun l hl => (hf.price l hl).1)
  have hmo : StrictMono (logGap (gaussianJ u c)) := by
    apply strictMono_of_deriv_pos
    intro s
    rw [(gaussianLogGap_deriv hs.law c s).deriv]
    exact gaussianM_pos hs.law c _
  have hg := hmo htj
  have hq : logGap (gaussianJ u c) (-c j) = log (u i / u k) + log (u k / u j) := by
    rw [logGap,neg_neg,← hP,← hs.mass j hj,log_div hi.ne' hj.ne',
      log_div hi.ne' hk.ne',log_div hk.ne' hj.ne']
    ring
  rw [hq] at hg
  linarith only [hw,hg,hm,pow_le_pow_left₀ (gaussianM_pos hs.law c 0).le h0.le 2]

variable [NeZero n]

theorem PriceSolution.near_min_obstruction (hs : PriceSolution α h u c)
    (ha : 1 < α) (hr : NearExtremaRange α (positiveSupport u).card)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u)
    (h3 : 2 < (positiveMasses u).card) :
    ∃ j, 0 < u j ∧ regFailure u c (α-1) (-c j) := by
  obtain ⟨i,j,k,hj,hjk,hki,hm⟩ := (hs.near_min_shape ha hr hmin).labels h3
  have hh := (NearExtremaRange.bounds hs ha hr).1
  rcases hs.reg_obstruction ha (by linarith only [hh]) hj hjk hki hm hmin with h|h
  · exact ⟨j,hj,h⟩
  obtain ⟨hn,hp,_,hq,_,_,hsplit⟩ := h
  have hk := hj.trans hjk
  have hi := hk.trans hki
  obtain ⟨_,_,_,hc⟩ := hs.price
  have htop : c i = 0 := by
    obtain ⟨l,hl,hl0⟩ := hs.top
    by_cases he : l = i
    · exact he ▸ hl0
    have hlu : u l < u i := by
      by_cases e : l = j
      · exact e.symm ▸ (hjk.trans hki)
      exact (hm l hl he e).trans_lt hki
    linarith only [hl0,hs.ordered ha hl hlu,(hc i hi).1]
  have hg := hs.near_three_gap ha hr hj hjk hki htop hn
  rcases hsplit with hl|hl
  · linarith only [hp,hl,hg]
  have hx : 0 < -c k := by linarith only [htop,hs.ordered ha hk hki]
  have h0 := triad_score_cap hs.law hn (v := c) (fun l hl => (hc l hl).1)
  have h1 : gaussianM u c (-c k)-(-c k) < gaussianM u c 0-0 :=
    gaussianM_difference hs.law c hx
  have hs' : gaussianM u c (-c k) ≤ 2 := by linarith only [h0,h1,hl]
  have hp' := (cone_first hs.law c hx).2.trans (mul_le_mul_of_nonneg_right hs' hx.le)
  have hP : u i = gaussianJ u c 0 := by rw [← htop]; exact hs.mass i hi
  rw [logGap,neg_neg,← hP,← hs.mass k hk] at hp'
  linarith only [hg,hq,hp',hl]

theorem gaussian_near_min_obstruction (ha : 1 < α) (hp : Law u) (he : entropy α u = h)
    (hr : NearExtremaRange α (positiveSupport u).card)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} u) :
    (positiveMasses u).card ≤ 2 ∨
      ∃ c, PriceSolution α h u c ∧ ∃ j, 0 < u j ∧ regFailure u c (α-1) (-c j) := by
  rcases le_or_gt (positiveMasses u).card 2 with h|h3
  · exact Or.inl h
  obtain ⟨c,hs⟩ := min_solution ha hp he hm
  refine Or.inr ⟨c,hs,hs.near_min_obstruction ha hr ?_ h3⟩
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

end Selection
