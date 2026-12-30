import MaxDirection
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace Selection
variable {n : ℕ} [NeZero n] {p c : Fin n → ℝ} {α h : ℝ}

theorem top_direction (r : Fin n → Fin n) {u : ℝ → Fin n → ℝ} {w : Fin n → ℝ} {i j k : Fin n} {t : ℝ}
    (ha : 1 < α) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hf : ∀ᶠ y in 𝓝 t, Law (u y) ∧ entropy α (u y) = h)
    (hd : ∀ l, HasDerivAt (fun z => u z l) (w l) t)
    (hj : w j = -1) (hz : ∀ l, l ≠ i → l ≠ j → l ≠ k → w l = 0)
    (hk : u t k < u t i)
    (hv : (c i-c j)*((u t i)^(α-1)-(u t k)^(α-1)) <
      (c i-c k)*((u t i)^(α-1)-(u t j)^(α-1))) :
    ∃ d : ℝ, HasDerivAt (fun y => gaussianFaceCost r (u y) c) d t ∧ 0 < d := by
  have hs : ∑ l, w l = 0 := by
    apply (HasDerivAt.sum (u := Finset.univ) (A := fun l y => u y l)
      (A' := w) (fun l _ => hd l)).unique
    exact (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq (hf.mono fun _ h => h.1.2)
  have hp : ∑ l, w l * (u t l)^(α-1) = 0 := by
    apply mul_left_cancel₀ (show α ≠ 0 by linarith)
    rw [mul_zero,Finset.mul_sum]
    have e : HasDerivAt (fun y => ∑ l, u y l ^ α) (∑ l, α * (w l * (u t l)^(α-1))) t := by
      apply HasDerivAt.sum (A := fun l y => (u y l)^α)
      intro l _
      convert (hd l).rpow_const (Or.inr ha.le) using 1
      ring
    exact e.unique ((hasDerivAt_const t (Real.exp ((1-α)*h))).congr_of_eventuallyEq
      (hf.mono fun _ h' => (entropy_fiber_eq_power h'.1 ha _).mp h'.2))
  have hw := max_arc_sum hij hik hjk hj hz
  have h1 := hw (fun _ => 1)
  simp only [mul_one,hs] at h1
  have h2 := (hw (fun l => (u t l)^(α-1))).symm.trans hp
  have hd' := HasDerivAt.sum (u := Finset.univ) (A := fun l y => u y l * c l)
    (A' := fun l => w l*c l) (fun l _ => (hd l).mul_const (c l))
  refine ⟨_,hd'.const_sub (faceB (gaussianSpace n) (fun i x => x i) r c),?_⟩
  rw [hw c]
  apply pos_of_mul_pos_left _ (sub_pos.mpr (Real.rpow_lt_rpow
    (hf.self_of_nhds.1.1 k) hk (sub_pos.mpr ha))).le
  have h3 : w k * ((u t k)^(α-1)-(u t i)^(α-1)) = (u t j)^(α-1)-(u t i)^(α-1) := by
    linarith only [h2,congrArg (· * (u t i)^(α-1)) h1]
  linarith only [hv,congrArg (· * (c k-c i)) h3,
    congrArg (· * (c i*((u t k)^(α-1)-(u t i)^(α-1)))) h1]

end Selection
