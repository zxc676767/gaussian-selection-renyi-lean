import Run18BandTestStation

/-! Three distinct ordered masses force the price-gap score to exceed an explicit quantity depending only on the two largest probabilities. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u t y z d : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

def scorelim18T (u z : ℝ) := (exp (u*z)-1)/u

theorem PriceSolution.scorelim18_force (hs : PriceSolution (1+u) h p v)
    (hu : 0 < u) (H : BandTest18Pair p (1+u) h i j)
    (hp : 0 < p k) (hl : p k < p j) :
    scorelim18T u (log (p i/p j)) < (v i-v j)*gaussianM p v (-v j) := by
  have ha := lt_add_of_pos_right (1:ℝ) hu
  obtain ⟨T,η,hf⟩ := hs.affine ha
  have ht := H.lt.trans_le (hf.stationary i (H.pos.trans H.lt)).2.1
  have hs' := (hs.full10_pair ha (hs.full10_window quad10_closed) hf hp hl ht).2.1
  have he := hs.bandtest18_ratio ha hf H.pos H.lt
  have hb := log_pos ((one_lt_div H.pos).mpr H.lt)
  have hm := bandtest18_positive (mul_pos (sub_pos.mpr ha) hb)
  have hh := mul_lt_mul_of_pos_left hs' hm
  rw [mul_one,← he,lowband18Ratio,add_sub_cancel_left] at hh
  rw [min12J,← div_div] at hh
  exact (div_lt_div_iff_of_pos_right hb).mp hh

end Selection
