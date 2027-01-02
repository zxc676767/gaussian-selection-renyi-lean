import Run18OrderSidesResult

/-! The nonnegative objective in the two-endpoint area test. A zero forces the given adjacent sizes at a genuine interior witness. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r : ℕ} {E : Set (ℕ × ℕ)}
variable [NeZero n]

def orderhit18W (n i j : ℕ) (x y u b : ℝ) :=
  ordersides18P x y u + (orderarea18I n i b x u + orderarea18I n j b u y)

theorem orderhit18_nonneg (hb : 0 < b) (i j : ℕ) (x y u : ℝ) :
    0 ≤ orderhit18W n i j x y u b :=
  add_nonneg (le_max_right _ _) (add_nonneg (orderarea18_nonneg hb _ _ _)
    (orderarea18_nonneg hb _ _ _))

theorem orderhit18_identify (hb : 0 < b) (hx : 0 < x) (hy : y < log n)
    (hxy : x < y) (hw : orderhit18W n i j x y u b ≤ 0) :
    u ∈ Ioo x y ∧ i = twinjump18J false n (1+b) u ∧ j = twinjump18J true n (1+b) u := by
  have hl := orderarea18_nonneg (n:=n) hb i x u
  have hr := orderarea18_nonneg (n:=n) hb j u y
  have hp : 0 ≤ ordersides18P x y u := le_max_right _ _
  rw [orderhit18W] at hw
  have he := ordersides18_middle (h:=u) hxy (by linarith only [hl,hr,hp,hw])
  exact ⟨he,ordersides18_force hb hx.le hy.le he (by linarith only [hl,hr,hp,hw])
    (by linarith only [hl,hr,hp,hw])⟩

def OrderHit18Transition (n : ℕ) (E : Set (ℕ × ℕ)) (b : ℝ) :=
  ∃ u ∈ twinjump18E n (1+b), (twinjump18J false n (1+b) u,
    twinjump18J true n (1+b) u) ∈ E

end Selection
