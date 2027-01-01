import Fill15Extrema
import Fill15Final

/-! Exact values and all optimizing laws. No assumption on the grid,
complex continuation or multiplicity of optimizers occurs here. -/
noncomputable section
open Set Real
namespace Selection

theorem gaussian15_empty (p : Fin 0 → ℝ) : ¬ Law p := by
  intro hp
  have h := hp.2
  simp at h

variable {n : ℕ} [NeZero n] {α h : ℝ} {p : Fin n → ℝ}

/-- A finite minimum and a reduced integral expression for the maximum.
Also covers dimension one and both entropy endpoints. -/
theorem gaussian15_extrema (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    ∃ z, IsLeast (↑(list12Values (fill15Top n α h) α h) : Set ℝ) z ∧
      ∀ p : Fin n → ℝ, Law p → entropy α p = h →
        ((IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔ gaussianWidth p = z) ∧
         (IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔
           gaussianWidth p = fill15Maximum n α h)) :=
  fill15_extrema mid15_analytic tile15_complete ha hh

/-- A winning integer code fixes the law up to permutation.
For the maximum the interior rows retain an angular variable. -/
theorem gaussian15_interiors (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    (Orbit11Opt false α h p ↔ ∃! i : ↥(fill15Keys n α h),
      ∃ σ : Equiv.Perm (Fin n), p = fill15Model i ∘ σ) ∧
    (Orbit11Opt true α h p ↔
      ∃ k l, (k,l) ∈ fill15UpperRows n h ∧ ∃ H : k+l+(n-(k+l)) ≤ n,
        ∃ u ∈ Ioo (0:ℝ) 1, orbit11Track k l (n-(k+l)) α h u = fill15Upper n α h ∧
          ∃ σ : Equiv.Perm (Fin n), p = orbit11Point α h u H ∘ σ) :=
  ⟨gaussian15_unique ha,fill15_upper ha hh⟩

theorem gaussian15_endpoints (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hb : h = 0 ∨ h = log n) :
    Orbit11Opt false α h p ∧ Orbit11Opt true α h p := by
  have heq (q : Fin n → ℝ) (hq : Law q ∧ entropy α q = h) :
      gaussianWidth p = gaussianWidth q := by
    rcases hb with h0|hl
    · have h1 := (entropy_eq_zero_iff hp ha).mp (he.trans h0)
      have h2 := (entropy_eq_zero_iff hq.1 ha).mp (hq.2.trans h0)
      exact (orbit12_vertex hp h1).trans (orbit12_vertex hq.1 h2).symm
    have h1 := (entropy_eq_log_iff hp ha).mp (he.trans hl)
    have h2 := (entropy_eq_log_iff hq.1 ha).mp (hq.2.trans hl)
    exact congrArg _ (funext fun i => (h1 i).trans (h2 i).symm)
  exact ⟨⟨hp,he,isMinOn_iff.mpr fun q hq => (heq q hq).le⟩,
    ⟨hp,he,isMaxOn_iff.mpr fun q hq => (heq q hq).ge⟩⟩

end Selection