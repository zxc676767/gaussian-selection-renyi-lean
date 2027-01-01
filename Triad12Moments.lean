import Triad12Quad
import NearMatch

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory

def triad12M := gaussianM (nearUniform 1) 0

def triad12P (s : ℝ) := gaussianJ (nearUniform 1) 0 (-s)

theorem triad12_ones : Law (nearUniform 1) := nearUniform_law (by decide)

theorem triad12_m_pos (s : ℝ) : 0 < triad12M s := gaussianM_pos triad12_ones 0 _

theorem triad12_p_pos (s : ℝ) : 0 < triad12P s := gaussianJ_pos triad12_ones 0 _

theorem triad12_arc (s : ℝ) (f : ℝ → ℝ) :
    arc10I s univ f = (∫ t, nearDensity (nearUniform 1) 0 s t*f t) * triad12P s := by
  unfold arc10I
  rw [← integral_mul_right]
  apply integral_congr_ae
  filter_upwards with t
  rw [indicator_of_mem (mem_univ t)]
  dsimp only [nearDensity,arc10W,triad12P]
  rw [nearUniform_one,div_mul_eq_mul_div,div_mul_cancel₀ _ (gaussianJ_pos triad12_ones _ _).ne']
  ring

theorem triad12_values (s : ℝ) :
    arc10I s univ (fun _ => 1) = triad12P s ∧
    arc10I s univ millsL = triad12M s*triad12P s ∧
    arc10I s univ millsQ = ((triad12M s)^2-deriv triad12M s)*triad12P s := by
  rw [triad12_arc,triad12_arc,triad12_arc,(near_first triad12_ones 0 s).2,
    (near_second triad12_ones 0 s).2]
  simp only [mul_one,(near_mass triad12_ones 0 s).2,one_mul,triad12M,
    nearSecond_eq triad12_ones,sub_sub_cancel,eq_self_iff_true,and_self]

theorem triad12_inputs {x : ℤ} (hx : 0 ≤ x) :
    let s := (x:ℝ)/1000
    Triad12In (triad12Sum x 16).1 (triad12P s) ∧
    Triad12In (triad12Sum x 16).2.1 (triad12M s*triad12P s) ∧
    Triad12In (triad12Sum x 16).2.2 (((triad12M s)^2-deriv triad12M s)*triad12P s) := by
  intro s
  obtain ⟨hp,hb,hq⟩ := triad12_values s
  rw [← hq,← hb,← hp]
  exact triad12_raw hx

end Selection
