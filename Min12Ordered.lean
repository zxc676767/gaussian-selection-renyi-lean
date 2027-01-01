import Tri8Box
import Min12Region

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {x y : ℝ}

theorem min12_labels_explicit (x y : ℝ) :
    let J := gaussianJ triadLaw (tri8Prices x y)
    J x = min12A x y ∧ J 0 = min12B x y ∧ J (-y) = min12C x y := by
  have h0 := tri8_mass tri8_card (tri8_pos 0) (tri8_pos 1) (tri8_pos 2)
    (by decide) (by decide) (by decide) (tri8Prices x y)
  have h1 := tri8_mass tri8_card (tri8_pos 1) (tri8_pos 0) (tri8_pos 2)
    (by decide) (by decide) (by decide) (tri8Prices x y)
  have h2 := tri8_mass tri8_card (tri8_pos 2) (tri8_pos 0) (tri8_pos 1)
    (by decide) (by decide) (by decide) (tri8Prices x y)
  have h20 : (2:Fin 3) ≠ 0 := by decide
  have h21 : (2:Fin 3) ≠ 1 := by decide
  have h10 : (1:Fin 3) ≠ 0 := by decide
  simp only [tri8Prices,h20,h21,h10,if_true,if_false,sub_zero,zero_sub,sub_neg_eq_add,zero_add,
    neg_neg,show -y-x=-(x+y) by ring,tri8_mass_eval] at h0 h1 h2
  exact ⟨h0,h1,h2⟩

/-- The logarithmic slope condition holds everywhere in the positive
quadrant, with no requirement that a stationary order exist. -/
theorem min12_ordered (hx : 0 < x) (hy : 0 < y) :
    0 < min12C x y ∧ min12C x y < min12B x y ∧ min12B x y < min12A x y ∧
    y*log (min12A x y/min12B x y) < x*log (min12B x y/min12C x y) := by
  obtain ⟨h1,h2,h3⟩ := min12_labels_explicit x y
  rw [← h1,← h2,← h3]
  have hm := gaussianJ_strictMono triadLaw_prob (tri8Prices x y)
  have ha := gaussianJ_pos triadLaw_prob (tri8Prices x y) x
  have hb := gaussianJ_pos triadLaw_prob (tri8Prices x y) 0
  have hc := gaussianJ_pos triadLaw_prob (tri8Prices x y) (-y)
  refine ⟨hc,hm (neg_neg_of_pos hy),hm hx,?_⟩
  have hz := add_pos hx hy
  have he : y/(x+y)+x/(x+y) = 1 := by rw [←add_div,add_comm y,div_self hz.ne']
  have hf : y/(x+y)*x+x/(x+y)*(-y) = 0 := by ring
  have hh := (gaussianJ_log_strictConcave triadLaw_prob (tri8Prices x y)).2
    (mem_univ x) (mem_univ (-y)) (by linarith only [hx,hy])
    (div_pos hy hz) (div_pos hx hz) he
  simp only [smul_eq_mul,hf] at hh
  simp only [div_mul_eq_mul_div,← add_div] at hh
  rw [div_lt_iff₀ hz] at hh
  rw [log_div ha.ne' hb.ne',log_div hb.ne' hc.ne']
  linarith only [hh]

end Selection
