import Run18TraceBase

/-! The original two-label entropy parameter is uniquely determined. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {ψ : ℝ → ℝ} {h : ℝ}

def trace18Level (ψ : ℝ → ℝ) (n : ℕ) := (n:ℝ) * ψ (1/(n:ℝ))

theorem trace18_boundary (hs : Trace18 ψ) :
    trace18B ψ 0 = 0 ∧ trace18B ψ (1/2) = trace18Level ψ 2 := by
  simp [trace18B,hs.zero,hs.one,trace18Level,show (1:ℝ)-(2:ℝ)⁻¹=(2:ℝ)⁻¹ by norm_num,two_mul]

theorem trace18_continuous (hs : Trace18 ψ) : ContinuousOn (trace18B ψ) (Icc 0 (1/2)) := by
  have h : Icc (0:ℝ) (1/2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
  refine (hs.cont.mono h).add (hs.cont.comp (continuousOn_const.sub continuousOn_id) ?_)
  intro x hx
  exact ⟨sub_nonneg.mpr (h hx).2,sub_le_self _ hx.1⟩

theorem trace18_unique (hs : Trace18 ψ) (hh : h ∈ Ioo 0 (trace18Level ψ 2)) :
    ∃! u, u ∈ Ioo (0:ℝ) (1/2) ∧ trace18B ψ u = h := by
  obtain ⟨hz,ht⟩ := trace18_boundary hs
  have hb : h ∈ Icc (trace18B ψ 0) (trace18B ψ (1/2)) :=
    ⟨hz.trans_le hh.1.le,hh.2.le.trans_eq ht.symm⟩
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2)
    (trace18_continuous hs) hb
  refine ⟨u,⟨⟨hu.1.lt_of_ne ?_,hu.2.lt_of_ne ?_⟩,he⟩,?_⟩
  · intro h'
    subst u
    exact hh.1.ne (hz.symm.trans he)
  · intro h'
    subst u
    exact hh.2.ne (he.symm.trans ht)
  · rintro v ⟨hv,hv'⟩
    exact (trace18_increasing hs).injOn (Ioo_subset_Icc_self hv) hu (hv'.trans he.symm)

end Selection
