import Triad11Fifth
import Sharp10Density

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory

variable {n : ℕ} {u : Fin n → ℝ}

theorem triad11_coordinate (i : Fin n) :
    (∫ x, (x i : ℝ)^2 ∂gaussianSpace n) = 1 := by
  have h : (∫ x, (x i : ℝ)^2 ∂gaussianSpace n) = 
      ∫ t, t^2 ∂(gaussianSpace n).map (fun x => x i) :=
    (integral_map (μ := gaussianSpace n) (φ := fun x => x i) (f := fun t : ℝ => t^2)
      (measurable_pi_apply i).aemeasurable
      (show Measurable (fun t : ℝ => t^2) by fun_prop).aestronglyMeasurable).symm
  rw [h,canonical_map,integral_stdGaussian_density]
  simpa only [mul_comm] using sharp10_pdf_var

def triad11Major (u : Fin n → ℝ) (x : Fin n → ℝ) := 42 + 6*∑ i ∈ positiveSupport u, (x i)^2

theorem triad11_major (hs : (positiveSupport u).card = 3) :
    Integrable (triad11Major u) (gaussianSpace n) ∧ (∫ x, triad11Major u x ∂gaussianSpace n) = 60 := by
  have hi (i : Fin n) (_ : i ∈ positiveSupport u) :
      Integrable (fun x => (x i : ℝ)^2) (gaussianSpace n) :=
    Integrable.of_integral_ne_zero (by rw [triad11_coordinate];norm_num)
  have hh := (integrable_finset_sum _ hi).const_mul 6
  have he : (∫ x, triad11Major u x ∂gaussianSpace n) = 60 := by
    unfold triad11Major
    rw [integral_add (integrable_const _) hh,integral_mul_left,integral_finset_sum _ hi]
    simp [triad11_coordinate,hs]
    norm_num
  exact ⟨Integrable.of_integral_ne_zero (by rw [he];norm_num),he⟩

theorem triad11_major_max (hp : Law u) (x : Fin n → ℝ) :
    42 + 6*(supportMax hp 0 x)^2 ≤ triad11Major u x := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup'
    (Finset.card_pos.mp (support_pos hp)) (fun j => x j + (0 : Fin n → ℝ) j)
  have le := Finset.single_le_sum (f := fun i => (x i)^2) (fun i _ => sq_nonneg _) hi
  unfold supportMax triad11Major
  rw [he,Pi.zero_apply,add_zero]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left le (by norm_num))

theorem triad11_center (hs : (positiveSupport u).card = 3) :
    gaussianJ u 0 = sharp9P := by
  have hh : positiveSupport (nearUniform 3) = Finset.univ := by
    ext i
    norm_num [mem_positiveSupport,nearUniform]
  have he : gaussianK u 0 = gaussianK (nearUniform 3) 0 := by
    funext t
    simp [gaussianK,Finset.prod_const,hs,hh]
  unfold sharp9P gaussianJ
  rw [he]

theorem triad11_move_max {d y : ℝ} (hp : Law u) {v : Fin n → ℝ}
    (hv : ∀ i, 0 < u i → v i ∈ Icc (-d) 0) (hy : y ∈ Icc (-d) 0)
    (x : Fin n → ℝ) : |supportMax hp v x-y-supportMax hp 0 x| ≤ d := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup'
    (Finset.card_pos.mp (support_pos hp)) (fun j => x j + v j)
  obtain ⟨j,hj,hf⟩ := Finset.exists_mem_eq_sup'
    (Finset.card_pos.mp (support_pos hp)) (fun j => x j + (0 : Fin n → ℝ) j)
  have h1 := Finset.le_sup' (fun j => x j + (0 : Fin n → ℝ) j) hi
  have h2 := Finset.le_sup' (fun j => x j + v j) hj
  rw [hf,Pi.zero_apply,Pi.zero_apply,add_zero,add_zero] at h1
  rw [he] at h2
  unfold supportMax
  rw [abs_le,he,hf,Pi.zero_apply,add_zero]
  exact ⟨by linarith only [h2,hy.2,(hv j (mem_positiveSupport.mp hj)).1],
    by linarith only [h1,hy.1,(hv i (mem_positiveSupport.mp hi)).2]⟩

end Selection
