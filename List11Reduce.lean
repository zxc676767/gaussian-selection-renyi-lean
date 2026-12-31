import Sweep11Exact

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h w : ℝ}

def List11Dichotomy (n : ℕ) [NeZero n] (α h : ℝ) :=
  ∀ p : Fin n → ℝ, Orbit11Opt false α h p →
    (positiveMasses p).card ≤ 2 ∨ (positiveSupport p).card = 3

/-- Only fixed dimension three is needed in addition to the finite endpoint list. -/
def List11Below (n : ℕ) [NeZero n] (α h w : ℝ) :=
  (∀ q ∈ reg8List n α h, w ≤ gaussianWidth q) ∧
  (3 ≤ n → h ≤ log 3 → w ≤ orbit11Answer false 3 α h)

theorem list11_sorted (ha : 1 < α) (ho : Orbit11Opt false α h p)
    (h2 : (positiveMasses p).card ≤ 2) :
    ∃ q ∈ reg8List n α h, ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  obtain ⟨hp,he,hm⟩ := ho
  have hl : IsLocalMinOn gaussianWidth (full10Face α h p) p := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact isMinOn_iff.mp hm r ⟨hr.1,hr.2.1⟩
  obtain ⟨v,hs⟩ := curve10_face_solution ha hp he hl
  have hc := reg8_pattern ha hp he h2 (hs.full10_min_shape ha (hs.full10_window quad10_closed) hl)
  obtain ⟨q,hq,σ,eq⟩ := twoList_orbit ha hp he h2
  have hw := hc.perm σ.symm
  rw [eq,show (q ∘ σ) ∘ σ.symm = q by ext i;simp] at hw
  exact ⟨q,⟨hq,hw⟩,σ,eq⟩

theorem list11_three (ha : 1 < α) (ho : Orbit11Opt false α h p)
    (hc : (positiveSupport p).card = 3) :
    3 ≤ n ∧ h ≤ log 3 ∧ orbit11Answer false 3 α h = gaussianWidth p := by
  have he := ho.2.1.symm.trans_le (entropy_le_log_support ho.1 ha)
  rw [hc] at he
  have he' := orbit11_min_answer ha ho.1 ho.2.1 ho.2.2
  obtain ⟨k,l,m,S,v,hv,hw,σ,rfl⟩ := (orbit11_opt_iff ha).mp ho
  rw [orbit11_support_perm,S.size ha hv] at hc
  have hn := hc.ge.trans S.1
  exact ⟨hn,by simpa using he,(S.min_transfer ha hc.le hn hv hw).symm.trans (hw.trans he')⟩

theorem list11_below (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) (hd : List11Dichotomy n α h) :
    List11Below n α h w ↔ w ≤ orbit11Answer false n α h := by
  constructor
  · intro hb
    obtain ⟨p,ho⟩ := orbit11_min_achieved ha hh
    rw [orbit11_min_answer ha ho.1 ho.2.1 ho.2.2]
    rcases hd p ho with h2|h3
    · obtain ⟨q,hq,σ,rfl⟩ := list11_sorted ha ho h2
      rw [gaussianWidth_perm]
      exact hb.1 q hq
    obtain ⟨hn,he,hw⟩ := list11_three ha ho h3
    exact (hb.2 hn he).trans_eq hw
  intro hw
  refine ⟨fun q hq => hw.trans (orbit11_min_bound ha hq.1.1 hq.1.2.1),?_⟩
  intro hn he
  exact hw.trans (orbit11_min_mono ha ⟨hh.1,by simpa using he⟩ hn)

theorem list11_test (ha : 1 < α) (hd : List11Dichotomy n α h) :
    Orbit11Opt false α h p ↔ Law p ∧ entropy α p = h ∧ List11Below n α h (gaussianWidth p) := by
  have ht (hp : Law p) (he : entropy α p = h) :=
    list11_below (w := gaussianWidth p) ha
      ⟨(entropy_nonneg hp ha).trans_eq he,he.symm.trans_le (entropy_le_log hp ha)⟩ hd
  constructor
  · rintro ⟨hp,he,hm⟩
    exact ⟨hp,he,(ht hp he).mpr (orbit11_min_answer ha hp he hm).ge⟩
  rintro ⟨hp,he,hb⟩
  exact ⟨hp,he,(orbit11_min_test ha hp he).mpr
    (le_antisymm ((ht hp he).mp hb) (orbit11_min_bound ha hp he))⟩

end Selection
