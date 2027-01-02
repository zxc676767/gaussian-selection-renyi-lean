import Run18RateWindowResult

/-! Past the last tabulated entropy no minimizer in a larger dimension can return to a smaller support. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem widewindow18_high (r : ℕ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h > (0:ℝ), rateuniversal18H r u < h →
      ratewindow18Set (r+2) u h = {r+3} ∧
      ∀ n ≥ r+2, ∀ k ∈ trsupp18Sizes n u h, r+2 < k := by
  filter_upwards [ratewindow18_result (r+2)] with u ht
  intro h hh hh'
  have he (i : Fin (r+2-1)) : ratewindow18H (r+2) u i < h := by
    have hle : i ≤ rateuniversal18Index r := by
      change i.val ≤ r
      omega
    exact (ht.1.monotone hle).trans_lt hh'
  have hl : Finset.univ.filter (fun i => ratewindow18H (r+2) u i < h) = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ => he i)
  have hr : Finset.univ.filter (fun i => ratewindow18H (r+2) u i ≤ h) = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ => (he i).le)
  have hw : ratewindow18Set (r+2) u h = {r+3} := by
    rw [ratewindow18Set,hl,hr,Finset.card_univ,Fintype.card_fin,
      show 2+(r+2-1) = r+3 by omega,Set.pair_eq_singleton]
  refine ⟨hw,?_⟩
  intro n hn k hk
  by_contra! hle
  have hi : k ∈ trsupp18Sizes n u h ∩ Iic (r+2+1) := ⟨hk,mem_Iic.mpr (by omega)⟩
  rcases ht.2 n hn h hh with hz|hz
  · rw [hz] at hi
    exact hi
  rw [hz,hw,mem_singleton_iff] at hi
  omega

end Selection
