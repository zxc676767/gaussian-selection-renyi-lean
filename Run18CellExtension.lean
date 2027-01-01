import Run18CellSharp
import Run18CellDisk

/-! Positive real part of any matching analytic continuation, including
all real tie locations covered by a full stencil. -/
noncomputable section
open Set
namespace Selection

variable {x y : ℝ} {d : Bool}

theorem Cell18Cover.box (hc : Cell18Cover x y) :
    x ∈ Icc (-0.25:ℝ) 2.25 ∧ y ∈ Icc (-0.25:ℝ) 4.25 := by
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩,_⟩ := hc.bounds
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem cell18_chart {G : ℝ → ℝ → ℝ} {F : ℂ → ℂ → ℂ}
    (he : Chart12Extends G F) (hg : Diag17Enclosed d (chart12Table G))
    (hc : Cell18Cover x y) : 0.0000023 < (F x y).re := by
  have hy' := hc.box.2
  obtain ⟨a,b,hab,hax,hby⟩ := hc
  have h0 := node12_site hab circle12_zero circle12_zero
  have h1 := chart12_coord_left (show a+11 ≤ 114 from Nat.le_of_lt_succ h0.1)
  have h2 := chart12_coord (show b+11 ≤ 214 from Nat.le_of_lt_succ h0.2.1)
  let row := fun i z => F (chart12Coord (a+i)) (chart12Move (chart12Coord (b+11)) z)
  let col := fun z => F (chart12Move (chart12Coord (a+11)) z) y
  let g := fun i j => chart12Table G (a+i) (b+j)
  have hid : col (chart12Delta x a) = F x y := by unfold col; rw [chart12_value]
  rw [←hid]
  exact cell18_re (show ‖col (chart12Delta x a) - g 11 11‖ < g 11 11 - 0.0000023 from by
    refine cell18_plane (row := row) (col := col) (g := g) hax hby ?_
      (chart12_regular he h1 hy').1 ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have h := node12_site hab hi circle12_zero
      exact (chart12_regular he (chart12_coord_left (Nat.le_of_lt_succ h.1)) h2).2
    · intro i hi j hj
      have h := node12_site hab hi hj
      unfold row
      rw [chart12_knot]
      exact chart12_grid he (Nat.le_of_lt_succ h.1) (Nat.le_of_lt_succ h.2.1)
    · intro i _
      unfold col row
      rw [chart12_knot,chart12_value]
    · exact fun i hi => diag17_bounds hg (node12_site hab hi circle12_zero)
    · exact fun i hi j hj => diag17_horiz hg hab hi hj
    · exact fun i hi => diag17_vert hg hab hi circle12_zero)

theorem cell18_off_ties (hr : Diag17Enclosed d (chart12Table (d17Fn d)))
    (hc : Cell18Cover x y) (ht : x*y*(x+y) ≠ 0) : 0.0000023 < d17Fn d x y := by
  obtain ⟨F,he⟩ := d17_analytic d
  have hh := cell18_chart he hr hc
  rw [(he x hc.box.1 y hc.box.2).1 ht,Complex.ofReal_re] at hh
  exact hh

end Selection
