import Run18WideBandInterior

/-! A closed-interval criterion in every dimension that accommodates the next support. This includes both ties and rules out appearances at any other positive entropy. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem wideband18_result (r : ℕ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, rateuniversal18H r u < rateuniversal18H (r+1) u ∧
      ∀ n ≥ r+3, ∀ h > (0:ℝ), r+3 ∈ trsupp18Sizes n u h ↔
        h ∈ Icc (rateuniversal18H r u) (rateuniversal18H (r+1) u) := by
  filter_upwards [wideband18_below r,widewindow18_high (r+1),wideband18_interior r,
    wideevent18_result r,wideevent18_result (r+1),ratewindow18_table (r+3)]
    with u hb ha hi hl hr ht
  have hlt : rateuniversal18H r u < rateuniversal18H (r+1) u :=
    ht.1 (show (⟨r,by omega⟩ : Fin (r+3-1)) < ⟨r+1,by omega⟩ from
      (show r < r+1 from Nat.lt_succ_self r))
  refine ⟨hlt,?_⟩
  intro n hn h hp
  constructor
  · intro hk
    refine ⟨le_of_not_gt fun hx => ?_,le_of_not_gt fun hx => ?_⟩
    · have := hb n (by omega) h hp hx (r+3) hk
      omega
    have := (ha h hp hx).2 n hn (r+3) hk
    omega
  rintro ⟨hx,hy⟩
  rcases hx.eq_or_lt with h0|h0
  · rw [← h0,(hl.2 n (by omega)).1.1]
    exact Or.inr rfl
  rcases hy.eq_or_lt with h1|h1
  · rw [h1,(hr.2 n hn).1.1]
    exact Or.inl rfl
  rw [hi n hn h hp h0 h1]
  exact rfl

end Selection
