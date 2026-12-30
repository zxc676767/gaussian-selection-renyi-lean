import MaxOptBox

/-! Derivative of a touching dual cost on a three-coordinate arc. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace Selection
variable {n : ℕ} [NeZero n] {p c : Fin n → ℝ} {α h : ℝ}

omit [NeZero n] in
theorem max_arc_sum {i j k : Fin n} {w : Fin n → ℝ} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (hj : w j = -1)
    (hz : ∀ l, l ≠ i → l ≠ j → l ≠ k → w l = 0) (v : Fin n → ℝ) :
    ∑ l, w l * v l = w i*v i - v j + w k*v k := by
  have e (l : Fin n) : w l * v l =
      (if l = i then w i*v i else 0) - (if l = j then v j else 0) +
      (if l = k then w k*v k else 0) := by
    by_cases hi : l = i
    · subst l; simp [hij,hik]
    by_cases he : l = j
    · subst l; simp [hij.symm,hj,hjk]
    by_cases hk : l = k
    · subst l; simp [hik.symm,hjk.symm]
    simp [hi,he,hk,hz l hi he hk]
  rw [Finset.sum_congr rfl (fun l _ => e l)]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]

theorem max_arc_direction (r : Fin n → Fin n) {u : ℝ → Fin n → ℝ} {w : Fin n → ℝ} {i j k : Fin n} {t : ℝ}
    (ha : 1 < α) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hf : ∀ᶠ y in 𝓝 t, Law (u y) ∧ entropy α (u y) = h)
    (hd : ∀ l, HasDerivAt (fun z => u z l) (w l) t)
    (hj : w j = -1) (hz : ∀ l, l ≠ i → l ≠ j → l ≠ k → w l = 0)
    (hk : u t i < u t k)
    (hv : (c i-c j)*((u t k)^(α-1)-(u t i)^(α-1)) <
      (c k-c i)*((u t i)^(α-1)-(u t j)^(α-1))) :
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
    (hf.self_of_nhds.1.1 i) hk (sub_pos.mpr ha))).le
  have h3 : w k * ((u t k)^(α-1)-(u t i)^(α-1)) = (u t j)^(α-1)-(u t i)^(α-1) := by
    linarith only [h2,congrArg (· * (u t i)^(α-1)) h1]
  linarith only [hv,congrArg (· * (c k-c i)) h3,
    congrArg (· * (c i*((u t k)^(α-1)-(u t i)^(α-1)))) h1]

end Selection
