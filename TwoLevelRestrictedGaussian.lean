import FullSupport
import TwoLevelRestrictedEnds

/-! The full-support theorem removes all smaller support indices for
a maximizing law with at most two positive levels. The number of levels
of an arbitrary maximizer is not assumed in the full-support theorem. -/
noncomputable section
namespace Selection
variable {n k l : ℕ} {p q : Fin n → ℝ} {α h : ℝ}

theorem TwoPattern.perm (ht : TwoPattern p k l) (σ : Equiv.Perm (Fin n)) :
    TwoPattern (p ∘ σ) k l := by
  obtain ⟨x,y,ht⟩ := ht
  exact ⟨x,y,ht.perm σ⟩

theorem fullLabel_low (hn : 0 < n) (hu : h < Real.log n) (hs : h ≤ Real.log 2)
    (hk : k ∈ fullLabels n h) : k = 1 := by
  have hi := (mem_fullLabels hn).mp hk
  have hk' : 0 < k := hi.1
  rcases hi.2.2.2 with ⟨he,hg⟩|⟨lo,_⟩
  · change k = n at he
    change h = Real.log k at hg
    rw [he] at hg
    exact (hu.ne hg).elim
  change Real.log k < h at lo
  have h₂ : (k:ℝ) < 2 := (Real.log_lt_log_iff
    (Nat.cast_pos.mpr hk') (by norm_num)).mp (lo.trans_le hs)
  have hlt : k < 2 := by exact_mod_cast h₂
  omega

theorem fullList_unique_low (hn : 0 < n) (hα : 1 < α) (hh : 0 < h)
    (hu : h < Real.log n) (hs : h ≤ Real.log 2) :
    ∃! p, p ∈ fullList n α h := by
  obtain ⟨p,⟨hp,ht⟩,hi⟩ := unique_Q hn hα hh hu
  refine ⟨p,hp,?_⟩
  intro q hq
  obtain ⟨k,⟨hk,ht'⟩,_⟩ := fullLabel_unique hn hα hq
  rw [fullLabel_low hn hu hs hk] at ht'
  exact hi q ⟨hq,ht'⟩

theorem orbit_pattern (hα : 1 < α) (hp : Law p) (he : entropy α p = h)
    (ht : TwoPattern p k l) :
    ∃ q ∈ twoList n α h, TwoPattern q k l ∧
      ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  obtain ⟨x,y,hxy⟩ := ht
  obtain ⟨q,hq,σ,eq⟩ := twoList_orbit hα hp he hxy.small
  have hq' : q = p ∘ σ.symm := by rw [eq]; ext i; simp
  refine ⟨q,hq,?_,σ,eq⟩
  rw [hq']
  exact TwoPattern.perm ⟨x,y,hxy⟩ _

theorem smallEnd_orbit (hn : 0 < n) (hα : 1 < α)
    (hh : h ∈ Set.Icc 0 (Real.log n)) :
    ∃ P : Fin n → ℝ, Law P ∧ entropy α P = h ∧ smallEnd P ∧ Antitone P ∧
      ∀ p : Fin n → ℝ, Law p → entropy α p = h → smallEnd p →
        ∃ σ : Equiv.Perm (Fin n), p = P ∘ σ := by
  obtain ⟨P,⟨hP,hE,hS,hT⟩,hu⟩ := unique_P hn hα hh
  refine ⟨P,hP,hE,hS,hT,?_⟩
  intro p hp he hs
  obtain ⟨q,hq,ht,σ,eq⟩ := orbit_pattern hα hp he ((smallEnd_iff hα hp he).mp hs)
  have hq' := hu q ⟨hq.1,hq.2.1,(smallEnd_iff hα hq.1 hq.2.1).mpr ht,hq.2.2.2⟩
  exact ⟨σ,eq.trans (by rw [hq'])⟩

variable [NeZero n]

theorem gaussian_max_two_orbit (hα : 1 < α) (hh : 0 < h)
    (hp : Law p) (he : entropy α p = h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p)
    (ht : (positiveMasses p).card ≤ 2) :
    ∃ q ∈ fullList n α h, IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} q ∧
      ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  obtain ⟨q,hq,σ,eq⟩ := twoList_orbit hα hp he ht
  have hf := gaussian_max_full_support hp hα hh he hm
  rw [eq] at hf
  have hq' : ∀ i, 0 < q i := fun i => by simpa using hf (σ.symm i)
  have hw : gaussianWidth p = gaussianWidth q :=
    (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
  exact ⟨q,⟨hq,hq'⟩,isMaxOn_iff.mpr fun r hr => (isMaxOn_iff.mp hm r hr).trans_eq hw,σ,eq⟩


theorem gaussian_Q_orbit (hα : 1 < α) (hh : 0 < h) (hu : h < Real.log n) :
    ∃ Q ∈ fullList n α h, TwoPattern Q 1 (n-1) ∧
      ∀ p : Fin n → ℝ, Law p → entropy α p = h →
        IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p →
        (∃ l, TwoPattern p 1 l) → ∃ σ : Equiv.Perm (Fin n), p = Q ∘ σ := by
  obtain ⟨Q,⟨hQ,hT⟩,uniq⟩ := unique_Q (NeZero.pos n) hα hh hu
  refine ⟨Q,hQ,hT,?_⟩
  rintro p hp he hm ⟨l,ht⟩
  have hf := gaussian_max_full_support hp hα hh he hm
  have hs := ht.support_card.symm.trans (support_all_iff.mp hf)
  obtain ⟨q,hq,hq',σ,eq⟩ := orbit_pattern hα hp he ht
  have hf' := support_all_iff.mpr (hq'.support_card.trans hs)
  rw [show l = n-1 by omega] at hq'
  have heq := uniq q ⟨⟨hq,hf'⟩,hq'⟩
  exact ⟨σ,eq.trans (by rw [heq])⟩

/-- In the low entropy range the full-support conclusion determines the
unique two-level possibility without a multiplicity hypothesis. -/
theorem gaussian_low_two_orbit (hα : 1 < α) (hh : 0 < h)
    (hu : h < Real.log n) (hs : h ≤ Real.log 2) :
    ∃ Q ∈ fullList n α h, TwoPattern Q 1 (n-1) ∧
      ∀ p : Fin n → ℝ, Law p → entropy α p = h →
        IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p →
        (positiveMasses p).card ≤ 2 → ∃ σ : Equiv.Perm (Fin n), p = Q ∘ σ := by
  obtain ⟨Q,⟨hQ,hT⟩,_⟩ := unique_Q (NeZero.pos n) hα hh hu
  have huniq := fullList_unique_low (NeZero.pos n) hα hh hu hs
  refine ⟨Q,hQ,hT,?_⟩
  intro p hp he hm ht
  obtain ⟨q,hq,_,σ,eq⟩ := gaussian_max_two_orbit hα hh hp he hm ht
  exact ⟨σ,eq.trans (by rw [huniq.unique hq hQ])⟩

/-- One maximizing law with at most two levels suffices to compare with
only the full-support labels. No analogous shape hypothesis on other
maximizers is required in this reduction. -/
theorem gaussian_fullList_test (hα : 1 < α) (hh : 0 < h)
    (hex : ∃ q : Fin n → ℝ, Law q ∧ entropy α q = h ∧ (positiveMasses q).card ≤ 2 ∧
      IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} q) :
    IsMaxOn gaussianWidth (fullList n α h) p ↔
      IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p := by
  constructor
  · intro hm
    obtain ⟨q,hq,he,ht,hmax⟩ := hex
    obtain ⟨s,hs,hmax',_⟩ := gaussian_max_two_orbit hα hh hq he hmax ht
    exact isMaxOn_iff.mpr fun r hr =>
      (isMaxOn_iff.mp hmax' r hr).trans (isMaxOn_iff.mp hm s hs)
  exact fun hm => hm.on_subset fun _ hr => ⟨hr.1.1,hr.1.2.1⟩

/-- A full entropy minimum belonging to the single-small or uniform class
has a determined support size and is a permutation of P. -/
theorem gaussian_P_orbit (hα : 1 < α) (hh : h ∈ Set.Icc 0 (Real.log n))
    (hex : ∃ p : Fin n → ℝ, Law p ∧ entropy α p = h ∧ smallEnd p ∧
      IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} p) :
    ∃ P : Fin n → ℝ, Law P ∧ entropy α P = h ∧ Antitone P ∧
      (positiveSupport P).card = ⌈Real.exp h⌉₊ ∧
      IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} P ∧
      ∀ q : Fin n → ℝ, Law q → entropy α q = h → smallEnd q →
        ∃ σ : Equiv.Perm (Fin n), q = P ∘ σ := by
  obtain ⟨P,hP,hE,hS,hT,hU⟩ := smallEnd_orbit (NeZero.pos n) hα hh
  obtain ⟨p,hp,he,hs,hm⟩ := hex
  obtain ⟨σ,eq⟩ := hU p hp he hs
  have hw : gaussianWidth p = gaussianWidth P :=
    (congrArg gaussianWidth eq).trans (gaussianWidth_perm P σ)
  exact ⟨P,hP,hE,hT,smallEnd_support hα hP hE hS,
    isMinOn_iff.mpr fun r hr => hw.symm.trans_le (isMinOn_iff.mp hm r hr),hU⟩

end Selection
