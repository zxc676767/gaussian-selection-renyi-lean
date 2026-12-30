import Arc10Row

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

/-- Each row uses two means, six pointwise signs and eight weighted integrals. -/
def Arc10Grid : Prop :=
  0 < arc10I 0 univ (arc10Score 0.9) ∧
  Arc10Tests 0.9 1.34 1.625 0.34 0.725 2.09 2.39 (-0.841) (-1.152) ∧
  Arc10Tests 1.34 1.78 2.875 1.17 2.075 3.36 3.8 0.102 (-0.249) ∧
  Arc10Tests 1.78 2.18 3.85 1.73 3.15 4.68 5.14 0.73 0.388 ∧
  Arc10Tests 2.18 2.54 4.675 2.18 3.975 5.9 6.32 1.213 0.879 ∧
  Arc10Tests 2.54 2.86 5.375 2.54 4.7 7.01 7.39 1.607 1.269 ∧
  Arc10Tests 2.86 3.15 6 2.86 5.325 8.01 8.35 1.945 1.598 ∧
  Arc10Tests 3.15 3.42 6.575 3.16 5.9 8.93 9.23 2.238 1.894 ∧
  Arc10Tests 3.42 3.66 7.075 3.41 6.425 9.75 10.03 2.544 2.164 ∧
  Arc10Tests 3.66 3.88 7.525 3.65 6.95 10.5 10.76 2.774 2.396 ∧
  Arc10Tests 3.88 4.09 7.95 3.87 7.35 11.18 11.42 3.033 2.633 ∧
  Arc10Tests 4.09 4.29 8.375 4.08 7.75 11.83 12.05 3.264 2.858 ∧
  Arc10Tests 4.29 4.47 8.725 4.27 8.1 12.42 12.64 3.54 3.06 ∧
  Arc10Tests 4.47 4.64 9.075 4.44 8.5 12.98 13.18 3.679 3.248 ∧
  Arc10Tests 4.64 4.79 9.4 4.6 8.825 13.48 13.68 3.874 3.411 ∧
  Arc10Tests 4.79 4.93 9.675 4.75 9.125 13.94 14.12 3.995 3.575 ∧
  Arc10Tests 4.93 5 9.825 4.82 9.225 14.27 14.43 4.132 3.714

set_option maxHeartbeats 1000000 in
theorem arc10_table (hg : Arc10Grid) : Slide10Test := by
  obtain ⟨h,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := hg
  have r0 := arc10_row 0.9 1.34 1.625 0.34 0.725 2.09 2.39 (-0.841) (-1.152) (by norm_num) h0
  have r1 := arc10_row 1.34 1.78 2.875 1.17 2.075 3.36 3.8 0.102 (-0.249) (by norm_num) h1
  have r2 := arc10_row 1.78 2.18 3.85 1.73 3.15 4.68 5.14 0.73 0.388 (by norm_num) h2
  have r3 := arc10_row 2.18 2.54 4.675 2.18 3.975 5.9 6.32 1.213 0.879 (by norm_num) h3
  have r4 := arc10_row 2.54 2.86 5.375 2.54 4.7 7.01 7.39 1.607 1.269 (by norm_num) h4
  have r5 := arc10_row 2.86 3.15 6 2.86 5.325 8.01 8.35 1.945 1.598 (by norm_num) h5
  have r6 := arc10_row 3.15 3.42 6.575 3.16 5.9 8.93 9.23 2.238 1.894 (by norm_num) h6
  have r7 := arc10_row 3.42 3.66 7.075 3.41 6.425 9.75 10.03 2.544 2.164 (by norm_num) h7
  have r8 := arc10_row 3.66 3.88 7.525 3.65 6.95 10.5 10.76 2.774 2.396 (by norm_num) h8
  have r9 := arc10_row 3.88 4.09 7.95 3.87 7.35 11.18 11.42 3.033 2.633 (by norm_num) h9
  have r10 := arc10_row 4.09 4.29 8.375 4.08 7.75 11.83 12.05 3.264 2.858 (by norm_num) h10
  have r11 := arc10_row 4.29 4.47 8.725 4.27 8.1 12.42 12.64 3.54 3.06 (by norm_num) h11
  have r12 := arc10_row 4.47 4.64 9.075 4.44 8.5 12.98 13.18 3.679 3.248 (by norm_num) h12
  have r13 := arc10_row 4.64 4.79 9.4 4.6 8.825 13.48 13.68 3.874 3.411 (by norm_num) h13
  have r14 := arc10_row 4.79 4.93 9.675 4.75 9.125 13.94 14.12 3.995 3.575 (by norm_num) h14
  have r15 := arc10_row 4.93 5 9.825 4.82 9.225 14.27 14.43 4.132 3.714 (by norm_num) h15
  have ht : Arc10Range 0.9 5 :=
    (arc10_join (arc10_join (arc10_join (arc10_join (arc10_join (arc10_join (arc10_join (arc10_join (arc10_join (arc10_join (arc10_join (arc10_join (arc10_join (arc10_join (arc10_join r0 r1) r2) r3) r4) r5) r6) r7) r8) r9) r10) r11) r12) r13) r14) r15)
  intro x hx S hs C hc h1 h5
  have hw := slide10_ray_law hs hc hx.1 h1 h5
  have hl := arc10_bound le_rfl hx.1 (by norm_num : (0:ℝ)<0.9) hs MeasurableSet.univ
    (subset_univ _) hc hw h
  exact ht x S C hs hc hw ⟨hl.le,h5⟩

theorem arc10_uniform (h : Arc10Grid) :
    ∃ ε > (0:ℝ), ∀ x p, Cap10Law x p → cap10D x p ≤ -ε :=
  slide10_uniform_iff.mp (arc10_table h)

end Selection
