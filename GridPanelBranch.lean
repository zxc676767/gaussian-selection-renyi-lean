import GridPanelRatio

/-! A radial continuation of the real logarithm by a finite sum of
principal logarithms of successive quotients. The original function
need not avoid the cut. -/
noncomputable section
open Set Complex
namespace Selection

def GridPanelLog (Φ : ℂ → ℂ) (a : ℝ) : Prop :=
  ∃ L : ℂ → ℂ,
    (∀ z ∈ gridPanelDisk, DifferentiableAt ℂ L z ∧ exp (L z) = Φ ((a:ℂ)*z)) ∧
    ∀ t : ℝ, L t = ↑(Real.log (gaussianPhi (a*t)))

variable {Φ : ℂ → ℂ}

theorem grid_panel_log_zero (he : ∀ t : ℝ, Φ t = gaussianPhi t) : GridPanelLog Φ 0 := by
  refine ⟨fun _ => ↑(Real.log (gaussianPhi 0)),?_,?_⟩
  · intro z _
    refine ⟨differentiableAt_const _,?_⟩
    have h := he 0
    rw [ofReal_zero] at h
    rw [ofReal_zero,zero_mul,h,← ofReal_exp,Real.exp_log (gaussianPhi_pos _)]
  intro t
  rw [zero_mul]

theorem grid_panel_log_step (hd : Differentiable ℂ Φ)
    (hn : ∀ z : ℂ, |z.im| ≤ 1.21 → Φ z ≠ 0)
    (he : ∀ t : ℝ, Φ t = gaussianPhi t) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hs : ∀ z ∈ gridPanelDisk, Φ ((b:ℂ)*z) / Φ ((a:ℂ)*z) ∈ slitPlane)
    (hl : GridPanelLog Φ a) : GridPanelLog Φ b := by
  obtain ⟨L,hL,hr⟩ := hl
  refine ⟨fun z => L z + log (Φ ((b:ℂ)*z) / Φ ((a:ℂ)*z)),?_,?_⟩
  · intro z hz
    have h₁ := hn _ (grid_panel_scale hz ha (hab.trans hb)).2
    have h₂ := hn _ (grid_panel_scale hz (ha.trans hab) hb).2
    have hD (r : ℝ) : DifferentiableAt ℂ (fun w : ℂ => Φ ((r:ℂ)*w)) z := by fun_prop
    refine ⟨(hL z hz).1.add (((hD b).div (hD a) h₁).clog (hs z hz)),?_⟩
    rw [exp_add,(hL z hz).2,exp_log (div_ne_zero h₂ h₁),mul_div_cancel₀ _ h₁]
  intro t
  dsimp only
  rw [hr,← ofReal_mul,← ofReal_mul,he,he,← ofReal_div,
    ← ofReal_log (div_pos (gaussianPhi_pos _) (gaussianPhi_pos _)).le,
    ← ofReal_add,Real.log_div (gaussianPhi_pos _).ne' (gaussianPhi_pos _).ne']
  congr 1
  ring

theorem grid_panel_log (Φ : ℂ → ℂ) (hd : Differentiable ℂ Φ)
    (hn : ∀ z : ℂ, |z.im| ≤ 1.21 → Φ z ≠ 0)
    (he : ∀ t : ℝ, Φ t = gaussianPhi t) :
    ∃ L : ℂ → ℂ, (∀ z ∈ gridPanelDisk, DifferentiableAt ℂ L z ∧ exp (L z) = Φ z) ∧
      ∀ t : ℝ, L t = ↑(Real.log (gaussianPhi t)) := by
  obtain ⟨n,hn',hstep⟩ := grid_panel_subdivide Φ hd.continuous hn
  have H (k : ℕ) (hk : k ≤ n) : GridPanelLog Φ ((k:ℝ)/n) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero,zero_div]
      exact grid_panel_log_zero he
    | succ k ih =>
      have ha : 0 ≤ (k:ℝ)/n := by positivity
      have hab : (k:ℝ)/n ≤ (↑(k+1:ℕ):ℝ)/n :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hn'.le
      have hb : (↑(k+1:ℕ):ℝ)/n ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hk)
      refine grid_panel_log_step hd hn he ha hab hb ?_ (ih (by omega))
      intro z hz
      apply hstep z hz _ _ ha hab hb
      rw [Nat.cast_add,Nat.cast_one,← sub_div,add_sub_cancel_left]
  have h := H n le_rfl
  rw [div_self hn'.ne'] at h
  simpa only [GridPanelLog,ofReal_one,one_mul] using h

end Selection
