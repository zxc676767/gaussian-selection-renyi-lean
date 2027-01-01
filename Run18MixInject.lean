import Run18MixMajor

/-! Coordinate embeddings preserve the independent Gaussian law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function Set
namespace Selection

variable {m n : ℕ} [NeZero m] {e : Fin m → Fin n}

theorem mix18_inject (he : Injective e) :
    iIndepFun (fun _ => inferInstance)
      (fun (i : Fin m) (x : Fin n → ℝ) => x (e i)) (gaussianSpace n) := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S U hU
  let g := invFun e
  have hg (i) : g (e i) = i := leftInverse_invFun he i
  have h : (⋂ i ∈ S, (fun x : Fin n → ℝ => x (e i)) ⁻¹' U i) =
      ⋂ j ∈ S.image e, (fun x : Fin n → ℝ => x j) ⁻¹' U (g j) := by
    ext x
    simp only [mem_iInter,mem_preimage,Finset.mem_image]
    constructor
    · rintro hh _ ⟨i,hi,rfl⟩
      rw [hg i]
      exact hh i hi
    intro hh i hi
    have ht := hh (e i) ⟨i,hi,rfl⟩
    rw [hg i] at ht
    exact ht
  rw [h,canonical_rectangle n (S.image e) (fun j => U (g j)),Finset.prod_image he.injOn]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [hg,←Measure.map_apply (measurable_pi_apply (e i)) (hU i hi),canonical_map]

variable [NeZero n] {p : Fin m → ℝ} {q : Fin n → ℝ}

theorem mix18_padding (he : Injective e) (hp : Law p) (hq : Law q)
    (hv : ∀ j, 0 < q j → j ∈ range e)
    (hd : ∀ d : Fin n → ℝ, ∑ j, q j * d j = ∑ i, p i * d (e i)) :
    gaussianWidth q = gaussianWidth p := by
  let Z := fun (i : Fin m) (x : Fin n → ℝ) => x (e i)
  have hm : ∀ i, Measurable (Z i) := fun i => measurable_pi_apply (e i)
  have hi : ∀ i, Integrable (Z i) (gaussianSpace n) :=
    fun i => (canonical_scores n).1 (e i)
  have hw : width (gaussianSpace n) Z p = gaussianWidth p :=
    width_canonical hm (mix18_inject he) (fun i => canonical_map n (e i)) p
  rw [←hw]
  apply le_antisymm
  · apply le_csInf (range_nonempty _)
    rintro _ ⟨a,rfl⟩
    let d := fun j => a (invFun e j)
    have hg (i) : d (e i) = a i := congrArg a (leftInverse_invFun he i)
    have hh := mix18_major hq d (topIntegrable hi a) (by
      intro x j hj
      obtain ⟨i,rfl⟩ := hv j hj
      rw [hg]
      exact le_topValue (fun k => Z k x + a k) i)
    rw [hd] at hh
    simp_rw [hg] at hh
    exact hh
  apply le_csInf (range_nonempty _)
  rintro _ ⟨d,rfl⟩
  have hz : Centered (gaussianSpace n) Z := fun i => (canonical_scores n).2.1 (e i)
  refine (width_le_cost hi hz hp (fun i => d (e i))).trans ?_
  rw [cost,cost,hd]
  apply sub_le_sub_right
  exact integral_mono (topIntegrable hi (fun i => d (e i)))
    (topIntegrable (canonical_scores n).1 d)
      (fun x => topValue_le fun i => le_topValue (fun j => x j + d j) (e i))

end Selection
