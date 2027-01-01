import Orbit12Uniform

/-! A uniform law winning alone separates the old problem from laws
with too many masses bounded away from zero. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection

variable {n d k : ℕ} [NeZero n] [NeZero d] {α w ε : ℝ} {p : Fin n → ℝ}

/-- At this width all maximizing laws for the entropy are uniform on k
labels. The witness is required in the definition. -/
def Orbit12Only (n : ℕ) [NeZero n] (α : ℝ) (k : ℕ) : Prop :=
  Orbit12Winner false α (orbit11UniformWidth k) (orbit11Uniform n k) ∧
    ∀ p : Fin n → ℝ, Orbit12Winner false α (orbit11UniformWidth k) p →
      (positiveSupport p).card = k ∧ ∀ i, 0 < p i → p i = (k:ℝ)⁻¹

def Orbit12Above (n : ℕ) [NeZero n] (α w : ℝ) (k : ℕ) : Prop :=
  ∀ p : Fin n → ℝ, Orbit12Winner false α w p → k < (positiveSupport p).card

theorem orbit12_above_change (ha : 1 < α) (hd : d ≤ n)
    (ht : Orbit12Above d α w k) (hk : k ≤ d) : Orbit12Above n α w k := by
  intro p ho
  apply lt_of_not_ge
  intro hc
  obtain ⟨q,hq,hr⟩ := orbit12_restrict ha hd ho (hc.trans hk)
  exact (ht q hq).not_le (hr.trans_le hc)

theorem orbit12_only_of_size (ha : 1 < α) (hk : 0 < k) (hn : k ≤ n)
    (hc : ∀ p : Fin n → ℝ, Orbit12Winner false α (orbit11UniformWidth k) p →
      (positiveSupport p).card = k) :
    Orbit12Only n α k := by
  obtain ⟨hp,he,hw,_⟩ := orbit12_uniform ha hk hn
  have htop := orbit12_top hp
  rw [hw] at htop
  obtain ⟨p,ho⟩ := orbit12_attained false ha htop
  have hu := orbit12_uniform_level ha hk ho (hc p ho)
  have hm : IsMaxOn (entropy α)
      {r | Law r ∧ gaussianWidth r = orbit11UniformWidth k} p := ho.2.2
  refine ⟨⟨hp,hw,isMaxOn_iff.mpr fun r h =>
    (isMaxOn_iff.mp hm r h).trans_eq (hu.trans he.symm)⟩,?_⟩
  intro q hq
  have hs := hc q hq
  have hq' := orbit12_uniform_level ha hk hq hs
  have hq'' : entropy α q = log (positiveSupport q).card := by rw [hs,hq']
  have heq := (entropy_eq_log_support_iff hq.1 ha).mp hq''
  rw [hs] at heq
  exact ⟨hs,fun i hi => heq i (mem_positiveSupport.mpr hi)⟩

theorem Orbit12Only.anchor (ho : Orbit12Only n α k)
    (ha : 1 < α) (hk : 0 < k) (hn : k ≤ n) :
    orbit11Answer false n α (log k) = orbit11UniformWidth k := by
  obtain ⟨hw,hm⟩ := (orbit12_dual ha).mp ho.1
  rw [(orbit12_uniform ha hk hn).2.1] at hm
  exact (hm.width12 ha).trans hw

theorem Orbit12Only.gap (ho : Orbit12Only n α k)
    (ha : 1 < α) (hk : 0 < k) (hn : k ≤ n) (hp : Law p)
    (he : log k ≤ entropy α p) (hc : k < (positiveSupport p).card) :
    orbit11UniformWidth k < gaussianWidth p := by
  have hw := ho.anchor ha hk hn
  rcases he.eq_or_lt with h|h
  · have hl : orbit11UniformWidth k ≤ gaussianWidth p :=
      hw.symm.trans_le (orbit11_min_bound ha hp h.symm)
    refine hl.lt_of_ne ?_
    intro heq
    have hm := (orbit11_min_test ha hp h.symm).mpr (heq.symm.trans hw.symm)
    have hopt : Orbit12Winner false α (orbit11UniformWidth k) p :=
      (orbit12_dual ha).mpr ⟨heq.symm,hp,rfl,by rw [← h];exact hm⟩
    exact hc.ne' (ho.2 p hopt).1
  have hh : entropy α p ∈ Icc 0 (log n) := ⟨entropy_nonneg hp ha,entropy_le_log hp ha⟩
  have hh' : log k ∈ Icc 0 (log n) :=
    ⟨log_nonneg (by exact_mod_cast hk),h.le.trans hh.2⟩
  exact hw.symm.trans_lt ((orbit12_order n false ha hh' hh h).trans_le
    (orbit11_min_bound ha hp rfl))

theorem Orbit12Only.tiny (ho : Orbit12Only n α k)
    (ha : 1 < α) (hk : 0 < k) (hn : k ≤ n) (hε : 0 < ε) :
    ∃ B > orbit11UniformWidth k, ∀ p : Fin n → ℝ,
      Law p → log k ≤ entropy α p → k < (positiveSupport p).card → gaussianWidth p < B →
      ∃ i, 0 < p i ∧ p i < ε := by
  let C := {p : Fin n → ℝ | ∃ s : {s : Finset (Fin n) // k < s.card}, ∀ i ∈ s.val, ε ≤ p i}
  have hc : IsClosed C := by
    unfold C
    simp_rw [setOf_exists,setOf_forall]
    exact isClosed_iUnion_of_finite fun s => isClosed_iInter fun i =>
      isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply i)
  let D := {p : Fin n → ℝ | Law p ∧ log k ≤ entropy α p} ∩ C
  have hd : IsCompact D := (entropy_floor_compact n ha (log k)).inter_right hc
  have hsep : ∃ B > orbit11UniformWidth k, ∀ p ∈ D, B ≤ gaussianWidth p := by
    by_cases hne : D.Nonempty
    · obtain ⟨q,hq,hm⟩ := hd.exists_isMinOn hne
        ((gaussianWidth_continuous n).mono fun _ hv => hv.1.1)
      obtain ⟨s,hs⟩ := hq.2
      have hsub : s.val ⊆ positiveSupport q :=
        fun i hi => mem_positiveSupport.mpr (hε.trans_le (hs i hi))
      exact ⟨_,ho.gap ha hk hn hq.1.1 hq.1.2
        (s.property.trans_le (Finset.card_le_card hsub)),isMinOn_iff.mp hm⟩
    exact ⟨_,lt_add_one _,fun p hp => (hne ⟨p,hp⟩).elim⟩
  obtain ⟨B,hB,hc'⟩ := hsep
  refine ⟨B,hB,?_⟩
  intro q hq he hs hw
  by_contra! ht
  exact hw.not_le (hc' q ⟨⟨hq,he⟩,⟨positiveSupport q,hs⟩,
    fun i hi => ht i (mem_positiveSupport.mp hi)⟩)

end Selection
