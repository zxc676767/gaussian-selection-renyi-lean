import Arc10Int

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

structure Arc10Pattern (f : ℝ → ℝ) (u V : ℝ) : Prop where
  cont : Continuous f
  bend : Osc9Shape f
  root : f u = 0
  tail : ∀ᶠ t in atTop, 0 < f t
  data : ∃ y z : ℝ, u < y ∧ y < z ∧ V < z ∧ 0 < f y ∧ f z < 0

theorem Arc10Pattern.partition {f : ℝ → ℝ} {u V : ℝ} (h : Arc10Pattern f u V) :
    (∀ t < u, f t ≤ 0) ∧
    ∃ b c : ℝ, b < c ∧ V < c ∧ (∀ t ∈ Ioo b c, f t < 0) ∧
      ∀ t ∈ Ioi u, t ∉ Ioo b c → 0 ≤ f t := by
  obtain ⟨y,z,hy,hz,hv,h1,h2⟩ := h.data
  have ht {t : ℝ} (ht : t ≤ u) : f t ≤ 0 := by
    rcases ht.eq_or_lt with he|he
    · exact (congrArg f he).le.trans h.root.le
    by_contra! hp
    exact (not_le_of_gt (h.bend he hy hz (h.root.trans_lt hp)))
      ((max_le h.root.le h2.le).trans h1.le)
  have hw : ∀ t ∈ Ioi u, f t < 0 → ∃ r < t, 0 < f r := by
    intro t ht' hf
    refine ⟨y,?_,h1⟩
    by_contra! hn
    rcases hn.eq_or_lt with he|he
    · exact hf.asymm (h1.trans_eq (congrArg f he.symm))
    exact (not_le_of_gt (h.bend (mem_Ioi.mp ht') he hz (hf.trans_eq h.root.symm)))
      ((max_le hf.le h2.le).trans h1.le)
  obtain ⟨r,hr,hr'⟩ := (h.tail.and (eventually_gt_atTop z)).exists
  obtain ⟨b,c,hz',hi,hj⟩ := osc9_pattern h.cont h.bend hw (mem_Ioi.mpr (hy.trans hz)) h2 hr' hr
  exact ⟨fun _ hh => ht hh.le,b,c,hz'.1.trans hz'.2,hv.trans hz'.2,hi,hj⟩

end Selection
