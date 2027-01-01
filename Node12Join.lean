import Circle12Join
import Node12Control

noncomputable section
open Set
namespace Selection

def chart12Table (G : ℝ → ℝ → ℝ) (i j : ℕ) := G (chart12Coord i) (chart12Coord j)

/-- All finite comparisons and interpolation errors are discharged.
The two remaining inputs are complex extension data and node enclosures. -/
theorem node12_positive {G : ℝ → ℝ → ℝ} {F : ℂ → ℂ → ℂ} {d : Bool}
    (he : Chart12Extends G F) (hg : Node12Enclosed d (chart12Table G))
    {x y : ℝ} (hx : x ∈ Ioc (0:ℝ) (23/12))
    (hy : y ∈ Ioc (0:ℝ) 4) (hs : x+y < 4) : 0 < G x y := by
  let a := chart12Center x
  let b := chart12Center y
  have hab : Node12Center a b := chart12_small hx hy hs
  have h0 := node12_site hab circle12_zero circle12_zero
  have h1 := chart12_coord_left (show a+11 ≤ 114 from Nat.le_of_lt_succ h0.1)
  have h2 := chart12_coord (show b+11 ≤ 214 from Nat.le_of_lt_succ h0.2.1)
  have hx' : x ∈ Icc (-0.25:ℝ) 2.25 := by constructor <;> linarith only [hx.1,hx.2]
  have hy' : y ∈ Icc (-0.25:ℝ) 4.25 := by constructor <;> linarith only [hy.1,hy.2]
  let row := fun i z => F (chart12Coord (a+i)) (chart12Move (chart12Coord (b+11)) z)
  let col := fun z => F (chart12Move (chart12Coord (a+11)) z) y
  let g := fun i j => chart12Table G (a+i) (b+j)
  refine circle12_plane (row := row) (col := col) (g := g)
    (chart12_floor hx.1).2 (chart12_floor hy.1).2 ?_
    (chart12_regular he h1 hy').1 ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have h := node12_site hab hi circle12_zero
    exact (chart12_regular he (chart12_coord_left (Nat.le_of_lt_succ h.1)) h2).2
  · intro i hi j hj
    have h := node12_site hab hi hj
    unfold row
    rw [chart12_knot]
    exact chart12_grid he (Nat.le_of_lt_succ h.1) (Nat.le_of_lt_succ h.2.1)
  · intro i _
    unfold col row b
    rw [chart12_knot,chart12_value]
  · unfold col a
    rw [chart12_value]
    exact (he x hx' y hy').1 (mul_ne_zero (mul_ne_zero hx.1.ne' hy.1.ne')
      (add_pos hx.1 hy.1).ne')
  · exact fun i hi => node12_bounds hg (node12_site hab hi circle12_zero)
  · exact fun i hi j hj => node12_horiz hg hab hi hj
  · exact fun i hi => node12_vert hg hab hi circle12_zero

end Selection
