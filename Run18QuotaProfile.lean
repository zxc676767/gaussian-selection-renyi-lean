import Run18MixSharp
import Run18BarrierTail

/-! The binary normal profile on the increasing half. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {u t : ℝ} {i j : Fin n}

theorem quota18_G (hu : u ∈ Ioo (0:ℝ) (1/2)) (ht : t ∈ Ioc (0:ℝ) u) :
    bin18G t ≤ bin18G u := by
  have hv : u < 1 := by linarith only [hu.2]
  obtain ⟨x,hx⟩ := bin18_inverse (show t ∈ Ioo (0:ℝ) 1 from ⟨ht.1,ht.2.trans_lt hv⟩)
  obtain ⟨y,hy⟩ := bin18_inverse (show u ∈ Ioo (0:ℝ) 1 from ⟨hu.1,hv⟩)
  have hz : gaussianPhi 0 = 1/2 := by
    have h := triad_phi_add_neg 0
    rw [neg_zero] at h
    linarith
  have hxy := gaussianPhi_strict.le_iff_le.mp (hx.trans_le (ht.2.trans_eq hy.symm))
  have hy0 := gaussianPhi_strict.lt_iff_lt.mp (hy.trans_lt (hu.2.trans_eq hz.symm))
  rw [← hx,← hy,bin18_profile,bin18_profile,barrier18_pdf,barrier18_pdf]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    nlinarith only [sq_nonneg (x-y),mul_nonneg (sub_nonneg.mpr hxy) (neg_nonneg.mpr hy0.le)]))
    (by unfold barrier18C; positivity)

def quota18Vec (i j : Fin n) (t : ℝ) :=
  mix18P t (Pi.single j 1) (Pi.single i 1)

omit [NeZero n] in
theorem quota18_vec_law (i j : Fin n) (ht : t ∈ Icc (0:ℝ) 1) :
    Law (quota18Vec i j t) :=
  mix18_law (mix18_atom j).1 (mix18_atom i).1 ht

theorem quota18_vec_width (hij : i ≠ j) (hu : u ∈ Ioo (0:ℝ) (1/2)) (ht : t ∈ Ioc (0:ℝ) u) :
    gaussianWidth (quota18Vec i j t) ≤ √2 * bin18G u := by
  have hv : t < 1 := ht.2.trans_lt (by linarith only [hu.2])
  exact (mix18_binary hij.symm (show t ∈ Ioo (0:ℝ) 1 from ⟨ht.1,hv⟩)).1.trans_le
    (mul_le_mul_of_nonneg_left (quota18_G hu ht) (sqrt_nonneg _))

end Selection
