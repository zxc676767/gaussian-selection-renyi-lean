import Run18TailTaylorExact
import Run18CenterErrorResult

/-! Scaled centered derivative and an exact two-term representation. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t : ℝ}


def tailtay18T (u h : ℝ) := (√(centerlaw18K u))^3 *
  centererr18D u (centerlaw18K u+h)

def tailtay18A (u : ℝ) := (√(centerlaw18K u))^3 *
  centererr18V u (centerlaw18K u)

def tailtay18B (u t : ℝ) := (√(centerlaw18K u))^3 * centererr18W u t / 2

def tailtay18C := (horizon18Z-1/2)/2

theorem tailtay18_scaled (hu : 0 < u) (hk : 0 < centerlaw18K u)
    (hh : 0 < centerlaw18K u+h) :
    ∃ c ∈ Ioo (0:ℝ) 1, tailtay18T u h = h * tailtay18A u +
      h^2 * tailtay18B u (centerlaw18K u+c*h) := by
  obtain ⟨c,hc,he⟩ := tailtay18_exact u hk hh
  refine ⟨c,hc,?_⟩
  rw [tailtay18T,he,centererr18_value hu hk,tailtay18A,tailtay18B]
  ring

theorem tailtay18_pick (u h : ℝ) :
    ∃ c ∈ Ioo (0:ℝ) 1, 0 < u ∧ 0 < centerlaw18K u ∧ 0 < centerlaw18K u+h →
      tailtay18T u h = h * tailtay18A u + h^2 * tailtay18B u (centerlaw18K u+c*h) := by
  by_cases hp : 0 < u ∧ 0 < centerlaw18K u ∧ 0 < centerlaw18K u+h
  · obtain ⟨c,hc,he⟩ := tailtay18_scaled hp.1 hp.2.1 hp.2.2
    exact ⟨c,hc,fun _ => he⟩
  exact ⟨1/2,by constructor <;> norm_num,fun hh => (hp hh).elim⟩

end Selection
