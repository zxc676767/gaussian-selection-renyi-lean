import Orbit11Exception

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u v : ℝ}

/-- The benchmark consists solely of the uniform row and the two-level
endpoint rows. It is evaluated by scale integrals at a fixed angle. -/
def Orbit11Benchmark (n : ℕ) (α h v : ℝ) : Prop :=
  ∀ k m : ℕ, Orbit11Strip false n k 0 m h → v ≤ orbit11Track k 0 m α h (1/2)

theorem Orbit11Index.fixed (I : Orbit11Index n) (hI : I.allowed false α h)
    (hl : I.l = 0) : I.u = 1/2 := by
  by_cases hm : I.m = 0
  · rw [allowed,if_pos hm] at hI
    exact hI.2.2.1
  rw [allowed,if_neg hm] at hI
  exact hI.2.pair hl

variable [NeZero n]

theorem orbit11_min_benchmark (ha : 1 < α) :
    Orbit11Benchmark n α h (orbit11Answer false n α h) := by
  intro k m S
  obtain ⟨hp,he,hw⟩ := S.feasible ha (show (1:ℝ)/2 ∈ Ioo 0 1 by norm_num)
  exact (orbit11_min_bound ha hp he).trans_eq hw

theorem Orbit11Benchmark.bound (hb : Orbit11Benchmark n α h v)
    (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) (hn : ¬Orbit11Exception n α h) :
    v ≤ orbit11Answer false n α h := by
  obtain ⟨p,hp,he,hm⟩ := orbit11_min_achieved ha hh
  obtain ⟨I,hI,σ,eq⟩ := Orbit11Index.min_cover ha hp he hm
  obtain ⟨S,hu⟩ := I.strip hI.1
  obtain ⟨he',hw⟩ := I.track ha hI.1
  have hl : I.l = 0 := by
    by_contra hl
    have hpat := (S.pattern ha hu).perm σ
    rw [he',← eq] at hpat
    exact hn ⟨p,⟨hp,he,hm⟩,by rw [hpat.three (Nat.pos_of_ne_zero hl)]; decide⟩
  have hc := (congrArg gaussianWidth eq).trans
    ((gaussianWidth_perm _ σ).trans (I.value ha hI.1))
  rw [orbit11_min_answer ha hp he hm,hc,← hw,I.fixed hI.1 hl,hl]
  exact hb _ _ (hl ▸ S)

theorem Orbit11Strip.exception (S : Orbit11Strip false n k l m h)
    (ha : 1 < α) (hl : 0 < l) (hu : u ∈ Ioo (0:ℝ) 1)
    (hb : Orbit11Benchmark n α h (orbit11Track k l m α h u)) :
    Orbit11Exception n α h := by
  by_contra hn
  obtain ⟨hp,he,hw⟩ := S.feasible ha hu
  have hh : h ∈ Icc 0 (log n) :=
    ⟨(entropy_nonneg hp ha).trans_eq he,he.symm.trans_le (entropy_le_log hp ha)⟩
  have hm := (orbit11_min_test ha hp he).mpr
    (le_antisymm (hw.trans_le (hb.bound ha hh hn)) (orbit11_min_bound ha hp he))
  exact hn ⟨_,⟨hp,he,hm⟩,by rw [(S.pattern ha hu).three hl]; decide⟩

theorem orbit11_row_benchmark (ha : 1 < α)
    (hw : ∃ q : Fin n → ℝ, Orbit11Opt false α h q ∧ Orbit11Pattern q k l m) :
    Orbit11Strip false n k l m h ∧
      ∃ u ∈ Ioo (0:ℝ) 1, Orbit11Benchmark n α h (orbit11Track k l m α h u) := by
  obtain ⟨S,ht⟩ := (orbit11_pattern_iff ha).mp hw
  obtain ⟨u,hu,he⟩ := (S.has_winner ha le_rfl le_rfl).mp ht
  exact ⟨S,u,hu,he.symm ▸ orbit11_min_benchmark ha⟩

end Selection
