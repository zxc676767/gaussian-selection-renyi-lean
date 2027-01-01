import Orbit12Chord
import Orbit12Strict
import Orbit12Place

/-! A strict implication comparing powers at two distinct orders.
The smaller law need not itself be an optimizer. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} {α γ δ w E : ℝ} {p q : Fin n → ℝ} {i j : Fin n}

theorem Orbit12Inner.interp (T : Orbit12Inner q i j E)
    (hp : Law p) (hq : Law q) (hz : p j = 0)
    (hs : ∀ k, 0 < p k → 0 < q k) (hm : ∀ k, p k ≤ p i) (ht : p i < q i)
    {F : ℝ → ℝ} (h1 : StrictMonoOn F (Icc 0 E)) (h2 : StrictAntiOn F (Icc E (p i)))
    (h3 : StrictMonoOn F (Ici (p i))) : ∑ k, F (p k) < ∑ k, F (q k) := by
  have hE := T.pos.trans_le T.lower
  have hE' := T.middle hp hq hz hs hm
  have hi := h3 (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht
  refine Finset.sum_lt_sum (fun k _ => ?_) ⟨i,Finset.mem_univ _,hi⟩
  by_cases hki : k = i
  · subst k; exact hi.le
  by_cases hkj : k = j
  · subst k; rw [hz]
    exact (h1 ⟨le_rfl,hE.le⟩ ⟨T.pos.le,T.lower⟩ T.pos).le
  rcases (hq.1 k).eq_or_lt with hk|hk
  · have h0 := le_antisymm (le_of_not_gt (mt (hs k) (not_lt.mpr hk.ge))) (hp.1 k)
    rw [h0,←hk]
  rw [T.center k hk hki hkj]
  rcases le_total (p k) E with h|h
  · exact h1.monotoneOn ⟨hp.1 k,h⟩ ⟨hE.le,le_rfl⟩ h
  exact h2.antitoneOn ⟨le_rfl,hE'.le⟩ ⟨h,hm k⟩ h

theorem Orbit12Inner.orders (T : Orbit12Inner q i j E)
    (hp : Law p) (hq : Law q) (hz : p j = 0)
    (hs : ∀ k, 0 < p k → 0 < q k) (hm : ∀ k, p k ≤ p i) (ht : p i < q i)
    (ha : 1 < α) (hg : α < γ) (he : entropy α q ≤ entropy α p) :
    entropy γ q < entropy γ p := by
  obtain ⟨u,v,b,hu,hv,h1,h2,h3⟩ :=
    orbit12_interp ha hg (T.pos.trans_le T.lower) (T.middle hp hq hz hs hm)
  have h := T.interp hp hq hz hs hm ht h1 h2 h3
  simp only [orbit12Interp,Finset.sum_sub_distrib,←Finset.mul_sum,hp.2,hq.2] at h
  have hα := mul_le_mul_of_nonneg_left ((orbit12_power ha hq hp).mp he) hv.le
  by_contra! h'
  have hγ := mul_le_mul_of_nonneg_left ((orbit12_power (ha.trans hg) hp hq).mp h') hu.le
  linarith only [h,hα,hγ]

variable [NeZero n]

theorem orbit12_orders (hd : 1 < δ) (ho : Orbit12Winner false δ w q)
    (hp : Law p) (hw : gaussianWidth p = w)
    (hs : (positiveSupport p).card < (positiveSupport q).card)
    (ha : 1 < α) (hg : α < γ) (he : entropy α q ≤ entropy α p) :
    entropy γ q < entropy γ p := by
  obtain ⟨hwidth,hopt⟩ := (orbit12_dual hd).mp ho
  obtain ⟨c,hc⟩ := min_solution hd ho.1 hopt.2.1 hopt.2.2
  obtain ⟨i,j,E,T⟩ := orbit12_inner hd ho ((Nat.succ_le_of_lt (support_pos hp)).trans_lt hs)
  obtain ⟨r,hr,heq,hz,hs',hm⟩ :=
    orbit12_place hp T.ne (T.pos.trans_le (T.lower.trans T.upper)) T.pos hs
  have hrw := (heq.width_eq hp hr).symm.trans (hw.trans hwidth.symm)
  have ht := T.top hd hc hr hz hs' hrw
  have hα := he.trans_eq (heq.entropy_eq hp hr ha)
  exact (T.orders hr ho.1 hz hs' hm ht ha hg hα).trans_eq
    (heq.entropy_eq hp hr (ha.trans hg)).symm

/-- For a fixed width, every entropy maximizer at a larger order has
support at most that of every entropy maximizer at the smaller order. -/
theorem orbit12_support_order (ha : 1 < α) (hg : α < γ)
    (hp : Orbit12Winner false α w p) (hq : Orbit12Winner false γ w q) :
    (positiveSupport q).card ≤ (positiveSupport p).card := by
  have hm : IsMaxOn (entropy α) {x | Law x ∧ gaussianWidth x = w} p := hp.2.2
  have hn : IsMaxOn (entropy γ) {x | Law x ∧ gaussianWidth x = w} q := hq.2.2
  by_contra! h
  have he := isMaxOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  exact (orbit12_orders (ha.trans hg) hq hp.1 hp.2.1 h ha hg he).not_le
    (isMaxOn_iff.mp hn p ⟨hp.1,hp.2.1⟩)

end Selection
