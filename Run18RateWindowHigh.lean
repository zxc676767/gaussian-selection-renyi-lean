import Run18RateWindowTable

/-! For entropy at or above the log of the smaller dimension only its full support size can survive the truncation. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {d k : ℕ}

def ratewindow18Set (d : ℕ) (u h : ℝ) : Set ℕ :=
  {2+(Finset.univ.filter (fun i => ratewindow18H d u i < h)).card,
   2+(Finset.univ.filter (fun i => ratewindow18H d u i ≤ h)).card}

theorem ratewindow18_high [NeZero d] (ht : ordouter18Law d 1 u (ratewindow18H d u))
    (hh : log ↑(d+1 : ℕ) ≤ h) :
    ratewindow18Set d u h = {d+1} := by
  have he (i : Fin (d-1)) := (ordcount18_inside ht i).2.trans_le hh
  have hl : Finset.univ.filter (fun i => ratewindow18H d u i < h) = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ => he i)
  have hr : Finset.univ.filter (fun i => ratewindow18H d u i ≤ h) = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ => (he i).le)
  have hd := NeZero.pos d
  rw [ratewindow18Set,hl,hr,Finset.card_univ,Fintype.card_fin,
    show 2+(d-1) = d+1 by omega,Set.pair_eq_singleton]

theorem ratewindow18_size (hu : 0 < u) (hh : log ↑(d+1 : ℕ) ≤ h)
    (hk : k ∈ trsupp18Sizes n u h) (hle : k ≤ d+1) : k = d+1 := by
  obtain ⟨p,ho,rfl⟩ := hk
  have hp := entropy_le_log_support ho.1 (lt_add_of_pos_right _ hu)
  rw [ho.2.1] at hp
  have hs : 0 < (positiveSupport p).card := support_pos ho.1
  exact le_antisymm hle (by
    exact_mod_cast (Real.log_le_log_iff (show 0 < ((d+1:ℕ):ℝ) by positivity)
      (Nat.cast_pos.mpr hs)).mp (hh.trans hp))

end Selection
