import Diagonal17Margin

/-! A closed cover by the very same 23-by-23 interpolation stencils.
At a tie choose the smaller eligible index. -/
noncomputable section
open Set
namespace Selection

def cell18Index (x : ℝ) : ℕ := ⌈48*x-3/4⌉₊
def Cell18Cover (x y : ℝ) : Prop :=
  ∃ a b : ℕ, Node12Center a b ∧ |chart12Delta x a| ≤ 1/2 ∧ |chart12Delta y b| ≤ 1/2

variable {x y : ℝ} {a : ℕ}

theorem cell18_delta : |chart12Delta x a| ≤ 1/2 ↔
    48*x-3/4 ≤ a ∧ (a:ℝ) ≤ 48*x+1/4 := by
  rw [abs_le]
  unfold chart12Delta chart12Coord
  push_cast
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith only [h1,h2]

theorem cell18_index (hx : 0 ≤ x) :
    |chart12Delta x (cell18Index x)| ≤ 1/2 ∧ (cell18Index x:ℝ) < 48*x+1/4 := by
  have hu : (cell18Index x:ℝ) < 48*x+1/4 := by
    unfold cell18Index
    rcases le_total (48*x-3/4) 0 with h|h
    · rw [Nat.ceil_eq_zero.mpr h,Nat.cast_zero]
      linarith only [hx]
    linarith only [Nat.ceil_lt_add_one h]
  exact ⟨cell18_delta.mpr ⟨Nat.le_ceil _,hu.le⟩,hu⟩

theorem cell18_least (hx : |chart12Delta x a| ≤ 1/2) : cell18Index x ≤ a :=
  Nat.ceil_le.mpr (cell18_delta.mp hx).1

theorem cell18_exact (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Cell18Cover x y ↔ Node12Center (cell18Index x) (cell18Index y) := by
  constructor
  · rintro ⟨a,b,⟨ha,hb,hc⟩,h1,h2⟩
    have hh := cell18_least h1
    have hk := cell18_least h2
    exact ⟨hh.trans ha,hk.trans hb,(Nat.add_le_add hh hk).trans hc⟩
  intro h
  exact ⟨_,_,h,(cell18_index hx).1,(cell18_index hy).1⟩

theorem cell18_triangle (hx : x ∈ Icc (0:ℝ) (371/192)) (hy : 0 ≤ y)
    (hs : x+y ≤ 385/96) : Cell18Cover x y := by
  have hm := (cell18_index hx.1).2
  have hn := (cell18_index hy).2
  have h1 : (cell18Index x:ℝ) < 93 := by linarith only [hm,hx.2]
  have h2 : (cell18Index y:ℝ) < 193 := by linarith only [hn,hs,hx.1]
  have h3 : (cell18Index x:ℝ)+cell18Index y < 193 := by linarith only [hm,hn,hs]
  exact (cell18_exact hx.1 hy).mpr ⟨Nat.le_of_lt_succ (by exact_mod_cast h1),
    Nat.le_of_lt_succ (by exact_mod_cast h2),Nat.le_of_lt_succ (by exact_mod_cast h3)⟩

end Selection
