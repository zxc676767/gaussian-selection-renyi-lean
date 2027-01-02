import Run18TraceBinary
import Run18BridgeOpt
import Run18MixVertex

/-! At every feasible trace level, the independent maximum exists and
determines both the joint Gaussian selection optimum and its maximizing laws. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {ψ : ℝ → ℝ} {n : ℕ} [NeZero n] {D h : ℝ}

theorem trace18_simplex (n : ℕ) (hs : Trace18 ψ) :
    ContinuousOn (trace18S ψ) {p : Fin n → ℝ | Law p} := by
  exact continuousOn_finset_sum _ (fun i _ =>
    hs.cont.comp (continuous_apply i).continuousOn
      (fun _ hp => ⟨hp.1 i,law_le_one hp i⟩))

theorem trace18_realize (hs : Trace18 ψ) (hh : h ∈ Icc 0 (trace18Level ψ n)) :
    ∃ p : Fin n → ℝ, Law p ∧ trace18S ψ p = h := by
  let i : Fin n := 0
  let u := fun _ : Fin n => (1:ℝ)/n
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hu : Law u := by
    refine ⟨fun j => by unfold u; positivity,?_⟩
    simp [u,hn.ne']
  have hu' : trace18S ψ u = trace18Level ψ n := by simp [trace18S,u,trace18Level]
  have hq := (mix18_atom i).1
  have hq' : trace18S ψ (Pi.single i 1) = 0 := by
    unfold trace18S
    refine Finset.sum_eq_zero ?_
    intro j _
    by_cases e : j = i
    · subst j
      rw [Pi.single_eq_same,hs.one]
    rw [Pi.single_eq_of_ne e,hs.zero]
  have hc : IsPreconnected {p : Fin n → ℝ | Law p} :=
    (convex_stdSimplex ℝ (Fin n)).isPreconnected
  exact hc.intermediate_value (a := Pi.single i 1) (b := u) hq hu (trace18_simplex n hs)
    (by rw [hq',hu']; exact hh)

theorem trace18_all (hd : 0 < D) (hs : Trace18 ψ) (hh : h ∈ Icc 0 (trace18Level ψ n)) :
    let S := {p : Fin n → ℝ | Law p ∧ trace18S ψ p = h}
    ∃ w, IsGreatest (gaussianWidth '' S) w ∧
      IsGreatest (bridge18Values D S) (bridge18Scale D * w) ∧
      ∀ p ∈ S, Bridge18Feasible D p (bridge18Scale D * w) ↔ IsMaxOn gaussianWidth S p := by
  intro S
  have hc : IsCompact {p : Fin n → ℝ | Law p} := isCompact_stdSimplex (Fin n)
  have hi : IsCompact S := hc.of_isClosed_subset
    (hc.isClosed.isClosed_eq (trace18_simplex n hs) (continuousOn_const (c := h)))
    (fun _ hp => hp.1)
  obtain ⟨q,hq,hm⟩ := hi.exists_isMaxOn (trace18_realize hs hh)
    ((gaussianWidth_continuous _).mono fun _ hp => hp.1)
  have hw : IsGreatest (gaussianWidth '' S) (gaussianWidth q) := by
    refine ⟨mem_image_of_mem _ hq,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact hm hp
  exact ⟨_,hw,bridge18_opt hd (fun _ hp => hp.1) hw⟩

end Selection
