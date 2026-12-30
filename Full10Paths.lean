import Full10Derivative

/-! Feasible two-sided differentiable curves give an intrinsic
definition of stationarity on the relative interior of a face. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p c d : Fin n → ℝ} {r : Fin n → Fin n}
variable {α h : ℝ} {u : ℝ → Fin n → ℝ}

def full10Face (α h : ℝ) (p : Fin n → ℝ) :=
  {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p}

def Full10Path (α h : ℝ) (p : Fin n → ℝ) (u : ℝ → Fin n → ℝ) (d : Fin n → ℝ) : Prop :=
  u 0 = p ∧ (∀ᶠ t in 𝓝 (0:ℝ), u t ∈ full10Face α h p) ∧
    ∀ i, HasDerivAt (fun t => u t i) (d i) 0

theorem Full10Path.direction (hf : Full10Path α h p u d) (ha : 1 < α) :
    faceDirection p d ∧ pricePair d (massWeight p α) = 0 := by
  obtain ⟨hu,hf,hd⟩ := hf
  have hs : ∑ i, d i = 0 := by
    apply (HasDerivAt.sum (u := Finset.univ) (A := fun i t => u t i)
      (A' := d) (fun i _ => hd i)).unique
    exact (hasDerivAt_const 0 (1:ℝ)).congr_of_eventuallyEq (hf.mono fun _ h => h.1.2)
  have hz (i : Fin n) (hi : p i = 0) : d i = 0 := by
    apply (hd i).unique
    apply (hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [hf] with t ht
    apply le_antisymm _ (ht.1.1 i)
    by_contra! h
    have hn : i ∈ positiveSupport p := ht.2.2 ▸ mem_positiveSupport.mpr h
    exact (ne_of_gt (mem_positiveSupport.mp hn)) hi
  refine ⟨⟨hz,hs⟩,?_⟩
  have he : ∑ i, d i * (u 0 i)^(α-1) = 0 := by
    apply mul_left_cancel₀ (show α ≠ 0 by linarith)
    rw [mul_zero,Finset.mul_sum]
    have e : HasDerivAt (fun y => ∑ i, u y i ^ α) (∑ i, α * (d i * (u 0 i)^(α-1))) 0 := by
      apply HasDerivAt.sum (A := fun i y => (u y i)^α)
      intro i _
      convert (hd i).rpow_const (Or.inr ha.le) using 1
      ring
    exact e.unique ((hasDerivAt_const 0 (Real.exp ((1-α)*h))).congr_of_eventuallyEq
      (hf.mono fun _ h' => (entropy_fiber_eq_power h'.1 ha _).mp h'.2.1))
  rw [hu] at he
  exact he

theorem Full10Path.tendsto (hf : Full10Path α h p u d) : Tendsto u (𝓝 (0:ℝ)) (𝓝 p) := by
  rw [← hf.1]
  exact tendsto_pi_nhds.mpr (fun i => (hf.2.2 i).continuousAt)

variable [NeZero n]

def Full10Stationary (α h : ℝ) (p : Fin n → ℝ) : Prop :=
  ∀ {u : ℝ → Fin n → ℝ} {d : Fin n → ℝ}, Full10Path α h p u d →
    HasDerivAt (fun t => gaussianWidth (u t)) 0 0

theorem Full10Path.deriv (hf : Full10Path α h p u d) (ha : 1 < α) (hp : Law p)
    (hr : Active p r) (hc : maxFaceOpt r (p,c)) :
    HasDerivAt (fun t => gaussianWidth (u t)) (-pricePair d c) 0 :=
  full10_path_deriv hp hr hc (hf.direction ha).1 hf.1
    (hf.2.1.mono fun _ h => ⟨h.1,h.2.2⟩) hf.2.2

theorem full10_local_stationary (ha : 1 < α) (hp : Law p)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p ∨
      IsLocalMaxOn gaussianWidth (full10Face α h p) p) : Full10Stationary α h p := by
  obtain ⟨r,hr⟩ := active_exists hp
  obtain ⟨c,hc⟩ := face_minimum (canonical_scores n).1 (canonical_scores n).2.1 hp hr
  intro u d hf
  have he := hf.deriv ha hp hr (c := c) hc
  have ht : Tendsto u (𝓝 (0:ℝ)) (𝓝[full10Face α h p] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf.tendsto,hf.2.1⟩
  have hz : -pricePair d c = 0 := by
    rcases hm with hm|hm
    · have hl : IsLocalMin (fun t => gaussianWidth (u t)) 0 := by
        show ∀ᶠ t in 𝓝 (0:ℝ), gaussianWidth (u 0) ≤ gaussianWidth (u t)
        rw [hf.1]
        exact ht.eventually hm
      exact hl.hasDerivAt_eq_zero he
    have hl : IsLocalMax (fun t => gaussianWidth (u t)) 0 := by
      show ∀ᶠ t in 𝓝 (0:ℝ), gaussianWidth (u t) ≤ gaussianWidth (u 0)
      rw [hf.1]
      exact ht.eventually hm
    exact hl.hasDerivAt_eq_zero he
  rwa [hz] at he

end Selection
