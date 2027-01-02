import Run18TailTieWitness

/-! Endpoint separation tests membership of the actual transition using only the limiting location. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trint18_match (hx : ε < |x-m|) (hy : ε < |y-m|) (ht : |t-m| < ε) :
    (t ∈ Icc x y ↔ m ∈ Ioo x y) ∧ (m ∈ Ioo x y → t ∈ Ioo x y) := by
  obtain ⟨h1,h2⟩ := abs_lt.mp ht
  have he : (x ≤ t ↔ x < m) ∧ (x < m → x < t) := by
    rcases lt_abs.mp hx with hp|hp
    · refine ⟨⟨?_,?_⟩,?_⟩ <;> intro h <;> linarith only [h,hp,h1,h2]
    constructor
    · exact ⟨fun _ => by linarith only [hp,h1,h2],fun _ => by linarith only [hp,h1]⟩
    exact fun _ => by linarith only [hp,h1]
  have hf : (t ≤ y ↔ m < y) ∧ (m < y → t < y) := by
    rcases lt_abs.mp hy with hp|hp
    · constructor
      · exact ⟨fun _ => by linarith only [hp,h1,h2],fun _ => by linarith only [hp,h2]⟩
      exact fun _ => by linarith only [hp,h2]
    refine ⟨⟨?_,?_⟩,?_⟩ <;> intro h <;> linarith only [h,hp,h1,h2]
  exact ⟨and_congr he.1 hf.1,fun h => ⟨he.2 h.1,hf.2 h.2⟩⟩

end Selection
