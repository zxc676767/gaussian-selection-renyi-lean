import Triad11Measure
import Triad11Tube

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

def triad11Shift (v : Triad11Vec) (s : ℝ) : Triad11Vec := fun i => s-v i

def triad11N : Law (nearUniform 3) := nearUniform_law (by decide : 0 < 3)

def triad11Max := supportMax triad11N 0

theorem triad11_density_integral (f : Triad11Vec → ℝ) :
    (∫ x, f x ∂gaussianSpace 3) = ∫ x, triad11Density x * f x := by
  let g := fun x => (triad11Density x).toNNReal
  have hg : Measurable g := triad11_density_cont.measurable.real_toNNReal
  rw [triad11_density_law]
  change (∫ x, f x ∂volume.withDensity (fun x => (g x : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul hg]
  simp only [g,NNReal.smul_def,smul_eq_mul,Real.coe_toNNReal _ (triad11_density_pos _)]

theorem triad11_pdf_add (v : Triad11Vec) (s : ℝ) (x : Triad11Vec) :
    supportMax triad11N v (x+triad11Shift v s) - s = triad11Max x := by
  have hb : (fun i => (x+triad11Shift v s) i + v i) = fun i => x i + s := by
    funext i
    simp only [Pi.add_apply,triad11Shift]
    ring
  unfold triad11Max supportMax
  rw [hb]
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' (Finset.card_pos.mp (support_pos triad11N))
    (fun i => x i + s)
  obtain ⟨j,hj,hf⟩ := Finset.exists_mem_eq_sup' (Finset.card_pos.mp (support_pos triad11N))
    (fun i => x i + (0 : Triad11Vec) i)
  have hu := Finset.le_sup' (fun i => x i + s) hj
  have hl := Finset.le_sup' (fun i => x i + (0 : Triad11Vec) i) hi
  rw [he] at hu
  rw [hf,Pi.zero_apply,Pi.zero_apply] at hl
  rw [he,hf,Pi.zero_apply]
  linarith only [hu,hl]

def triad11Readout (f : ℝ → ℝ) (v : Triad11Vec) (s : ℝ) (x : Triad11Vec) :=
  triad11Density (x+triad11Shift v s) * f (triad11Max x)

theorem triad11_readout (f : ℝ → ℝ) (v : Triad11Vec) (s : ℝ) :
    (∫ x, f (supportMax triad11N v x-s) ∂gaussianSpace 3) =
      ∫ x, triad11Readout f v s x := by
  rw [triad11_density_integral,← integral_add_right_eq_self _ (triad11Shift v s)]
  simp only [triad11_pdf_add,triad11Readout]

theorem triad11_readout_int {f : ℝ → ℝ} {v : Triad11Vec} {s : ℝ}
    (h : Integrable (fun x => f (supportMax triad11N v x-s)) (gaussianSpace 3)) :
    Integrable (triad11Readout f v s) := by
  rw [triad11_density_law,integrable_withDensity_iff_integrable_smul'
    triad11_density_cont.measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))] at h
  have hh := h.comp_add_right (triad11Shift v s)
  simpa only [triad11Readout,triad11_pdf_add,ENNReal.toReal_ofReal (triad11_density_pos _),
    smul_eq_mul] using hh

end Selection
