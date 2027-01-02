import Run18RateUniversalResult

/-! For a fixed dimension the entire small-order table can use entries defined independently in the least dimensions containing the relevant pairs. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def ratewindow18H (d : ℕ) (u : ℝ) (i : Fin (d-1)) := rateuniversal18H i.val u

theorem ratewindow18_equal (d : ℕ) [NeZero d] :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ratewindow18H d u = rateevent18H d u := by
  have he : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ i : Fin (d-1), ∀ h : ℝ,
      (∃ n, rateuniversal18Tie n i.val u h) ↔ h = rateuniversal18H i.val u :=
    eventually_all.mpr fun i => rateuniversal18_unique i.val
  filter_upwards [he,rateevent18_identify d] with u hi ht
  funext i
  obtain ⟨hh,hl,hr⟩ := (ht i _).mpr rfl
  exact ((hi i _).mp ⟨d,hh.1,hl,hr⟩).symm

theorem ratewindow18_table (d : ℕ) [NeZero d] :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ordouter18Law d 1 u (ratewindow18H d u) := by
  filter_upwards [rateevent18_table d,ratewindow18_equal d] with u ht he
  rwa [he]

end Selection
