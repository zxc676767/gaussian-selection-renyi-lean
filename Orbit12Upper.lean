import Orbit12Spread
import Orbit12Inner

/-! Along the sorted upper path a larger first mass determines the
direction of comparison, even between different multiplicities. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection
variable {n : ℕ} [NeZero n] {p q : Fin n → ℝ} {α w : ℝ}

structure Orbit12High (p : Fin n → ℝ) : Prop where
  law : Law p
  sorted : Antitone p
  pos : ∀ i, 0 < p i
  tail : ∀ i j, i < j → p i < p 0 → ∀ k, p j ≤ p k

theorem orbit12_high (ha : 1 < α) (hw : 0 < w) (hs : Antitone p)
    (ho : Orbit12Winner true α w p) : Orbit12High p := by
  obtain ⟨he,hop⟩ := (orbit12_dual ha).mp ho
  have hpos : 0 < entropy α p := by
    refine lt_of_le_of_ne (entropy_nonneg ho.1 ha) fun h => ?_
    have h1 := (entropy_eq_zero_iff ho.1 ha).mp h.symm
    exact hw.ne' (he.symm.trans (orbit12_vertex ho.1 h1))
  have hp := gaussian_max_full_support ho.1 ha hpos rfl hop.2.2
  have hm : IsLocalMaxOn gaussianWidth (full10Face α (entropy α p) p) p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMaxOn_iff.mp hop.2.2 q ⟨hq.1,hq.2.1⟩
  obtain ⟨hc,ht⟩ := (theorem21 ha ho.1 rfl).maximum hm
  refine ⟨ho.1,hs,hp,?_⟩
  intro i j hij htop k
  by_contra! h
  rcases (hs hij.le).eq_or_lt with he'|hl
  · exact hij.ne ((ht k i 0 (hp k) (h.trans_eq he') htop).unique rfl he')
  exact orbit12_not_four hc (hp k) h hl htop

theorem Orbit12High.raise (T : Orbit12High p) (U : Orbit12High q)
    (hw : gaussianWidth p = gaussianWidth q) (ht : p 0 ≤ q 0)
    (i : Fin n) (hi : p i < q i) (hl : p i < p 0) :
    ∀ k, q i ≤ q k := by
  have hne : p ≠ q := fun h => hi.ne (congrFun h i)
  obtain ⟨a,b,_,hb,hab⟩ := orbit12_exchange T.law U.law hne (fun k _ => T.pos k) hw
  rcases lt_trichotomy i b with h|h|h
  · exact False.elim (hab.not_le (T.tail i b h hl a))
  · subst b;exact False.elim (hi.asymm hb)
  exact U.tail b i h (hb.trans_le ((T.sorted (orbit12_zero_le b)).trans ht))

theorem Orbit12High.same (T : Orbit12High p) (U : Orbit12High q)
    (hw : gaussianWidth p = gaussianWidth q) (ht : p 0 = q 0) : p = q := by
  by_contra hne
  obtain ⟨a,b,_,hb,hab⟩ := orbit12_exchange U.law T.law (Ne.symm hne)
    (fun k _ => U.pos k) hw.symm
  have hl := hb.trans_le ((U.sorted (orbit12_zero_le b)).trans_eq ht.symm)
  exact hab.not_le (T.raise U hw ht.le b hb hl a)

theorem Orbit12High.spread (T : Orbit12High p) (U : Orbit12High q)
    (hw : gaussianWidth p = gaussianWidth q) (ht : p 0 < q 0) :
    Orbit12Spread p q := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ q Finset.univ_nonempty
  have hmin (i) := hj i (Finset.mem_univ _)
  have hE := U.pos j
  have hA : q j < p 0 := orbit12_under T.law U.law T.sorted ht
    (fun i h => False.elim (h.not_le (hmin i)))
  refine ⟨T.law,U.law,ht,q j,hE,hA,?_⟩
  intro F h1 h2 h3
  have h0 := h3 (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨0,Finset.mem_univ _,h0⟩
  have hi := T.sorted (orbit12_zero_le i)
  rcases le_or_gt (q i) (p i) with h|h
  · exact h2.antitoneOn ⟨hmin i,h.trans hi⟩ ⟨(hmin i).trans h,hi⟩ h
  rcases hi.eq_or_lt with hi|hi
  · rw [hi]
    exact (h3 (mem_Ici.mpr le_rfl) (mem_Ici.mpr (hi.ge.trans h.le)) (hi.ge.trans_lt h)).le
  have he := le_antisymm (T.raise U hw ht.le i h hi j) (hmin i)
  rw [he]
  exact orbit12_interp_peak hE hA h1 h2 (T.pos i).le hi.le

end Selection
