import Circle12Plane
import Disk12Hessian

noncomputable section
open Set Metric
namespace Selection

def chart12Coord (i : ℕ) : ℝ := (4*i-43)/192
def chart12Center (x : ℝ) : ℕ := ⌊48*x + 1/4⌋₊
def chart12Delta (x : ℝ) (i : ℕ) := 48*(x - chart12Coord (i+11))
def chart12Move (x : ℝ) (z : ℂ) := (x:ℂ) + z/48

theorem chart12_knot (a i : ℕ) :
    chart12Move (chart12Coord (a+11)) (circle12Pt i) = (chart12Coord (a+i) : ℂ) := by
  unfold chart12Move chart12Coord circle12Pt
  push_cast
  ring

theorem chart12_value (x : ℝ) (i : ℕ) :
    chart12Move (chart12Coord (i+11)) (chart12Delta x i) = (x:ℂ) := by
  unfold chart12Move chart12Delta
  push_cast
  ring

theorem chart12_floor {x : ℝ} (hx : 0 < x) :
    (chart12Center x:ℝ) ≤ 48*x+1/4 ∧ |chart12Delta x (chart12Center x)| ≤ 1/2 := by
  have h0 : 0 ≤ 48*x+1/4 := by positivity
  have hl := Nat.floor_le h0
  have hu := Nat.lt_floor_add_one (48*x+1/4)
  refine ⟨hl, abs_le.mpr ?_⟩
  unfold chart12Delta chart12Coord chart12Center
  push_cast
  constructor <;> linarith only [hl,hu]

theorem chart12_small {x y : ℝ} (hx : x ∈ Ioc (0:ℝ) (23/12))
    (hy : y ∈ Ioc (0:ℝ) 4) (hs : x+y < 4) :
    chart12Center x ≤ 92 ∧ chart12Center y ≤ 192 ∧
    chart12Center x + chart12Center y ≤ 192 := by
  have hm := (chart12_floor hx.1).1
  have hn := (chart12_floor hy.1).1
  have h1 : (chart12Center x:ℝ) < 93 := by linarith only [hm,hx.2]
  have h2 : (chart12Center y:ℝ) < 193 := by linarith only [hn,hy.2]
  have h3 : (chart12Center x:ℝ)+chart12Center y < 193 := by linarith only [hm,hn,hs]
  exact ⟨Nat.le_of_lt_succ (by exact_mod_cast h1),
    Nat.le_of_lt_succ (by exact_mod_cast h2),Nat.le_of_lt_succ (by exact_mod_cast h3)⟩

theorem chart12_coord {i : ℕ} (hi : i ≤ 214) :
    chart12Coord i ∈ Icc (-0.25:ℝ) 4.25 := by
  have hm : (i:ℝ) ≤ 214 := by exact_mod_cast hi
  unfold chart12Coord
  constructor <;> linarith only [hm, Nat.cast_nonneg (α := ℝ) i]

theorem chart12_coord_left {i : ℕ} (hi : i ≤ 114) :
    chart12Coord i ∈ Icc (-0.25:ℝ) 2.25 := by
  have hm : (i:ℝ) ≤ 114 := by exact_mod_cast hi
  exact ⟨(chart12_coord (by omega : i ≤ 214)).1,by unfold chart12Coord; linarith only [hm]⟩

theorem chart12_radius {x : ℝ} (hx : x ∈ Icc (-0.25:ℝ) 4.25)
    {z : ℂ} (hz : z ∈ sphere (0:ℂ) 41.5) :
    ‖chart12Move x z‖ ≤ 5.75 := by
  have he : ‖z‖ = 41.5 := by simpa [mem_sphere] using hz
  have hm : |x| ≤ 4.25 := abs_le.mpr ⟨by linarith only [hx.1],hx.2⟩
  unfold chart12Move
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs,norm_div,Complex.norm_ofNat,he]
  linarith only [hm]

/-- A joint analytic extension restricted to one translating disk. -/
def Chart12Diagonal (F : ℂ → ℂ → ℂ) (x y : ℂ) : Prop :=
  DiffContOnCl ℂ (fun z => F (x+z) (y+z)) (ball 0 (1/4)) ∧
  ∀ z : ℂ, ‖z‖ = 1/4 → ∃ a : Disk12Data, a.bounded ∧
    disk12W (x+z) (y+z)^3 * F (x+z) (y+z) = disk12HN (x+z) (y+z) a

theorem chart12_bound {F : ℂ → ℂ → ℂ} {x y : ℂ}
    (hx : ‖x‖ ≤ 5.75) (hy : ‖y‖ ≤ 5.75) (h : Chart12Diagonal F x y) :
    ‖F x y‖ ≤ 1698693120000 := by
  have hh := disk12_h_bound (x := x) (y := y) h.1 (by
    intro z hz
    exact ⟨(norm_add_le x z).trans (by linarith only [hx,hz]),
      (norm_add_le y z).trans (by linarith only [hy,hz]),h.2 z hz⟩)
  simpa using hh

end Selection
