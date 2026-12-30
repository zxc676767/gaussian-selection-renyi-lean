import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A shift comparison on a half-line. No limit interchange or
differentiation of an improper integral is used. -/
noncomputable section
namespace Selection

theorem spot_barrier {g : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hb : ∀ t ≥ x, g t ≤ 1)
    (hr : ∀ t ≥ x, (t+1)*g t ≤ t*g (t+1)) : g x ≤ 0 := by
  have step (n : ℕ) : (x+n)*g x ≤ x*g (x+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : x ≤ x+n := le_add_of_nonneg_right (Nat.cast_nonneg n)
      have hp := hx.trans_le h
      push_cast
      rw [← add_assoc]
      apply le_of_mul_le_mul_left _ hp
      linarith only [mul_le_mul_of_nonneg_left ih (show 0 ≤ x+n+1 by linarith),
        mul_le_mul_of_nonneg_left (hr _ h) hx.le]
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (x/g x)
  rw [div_lt_iff₀ h] at hn
  linarith only [hn,step n,mul_pos hx h,
    mul_le_mul_of_nonneg_left (hb _ (le_add_of_nonneg_right (Nat.cast_nonneg n))) hx.le]

theorem spot_strict_barrier {g : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hb : ∀ t ≥ x, g t ≤ 1)
    (hr : ∀ t ≥ x, (t+1)*g t < t*g (t+1)) : g x < 0 := by
  have hs := spot_barrier (g := g) (show 0 < x+1 by linarith)
    (fun t ht => hb t (by linarith)) (fun t ht => (hr t (by linarith)).le)
  exact neg_of_mul_neg_right ((hr x le_rfl).trans_le (mul_nonpos_of_nonneg_of_nonpos hx.le hs))
    (by linarith)

theorem spot_shift_anti {g f : ℝ → ℝ}
    (hg : ∀ t : ℝ, 0 < t → 0 ≤ g t ∧ g t ≤ 1)
    (hf : ∀ t : ℝ, 0 < t → 0 < f t)
    (hd : ∀ x y : ℝ, 0 < x → x < y → f y < f x)
    (hr : ∀ t : ℝ, 0 < t → (t+1)*g t = f t + t*g (t+1))
    (x y : ℝ) (hx : 0 < x) (hxy : x < y) : g y < g x := by
  have hcap (s : ℝ) (hs : 0 < s) : g s ≤ f s := by
    apply sub_nonpos.mp
    apply spot_barrier (g := fun t => g t - f s) hs
    · intro t ht
      linarith only [(hg t (hs.trans_le ht)).2,hf s hs]
    intro t ht
    have hle : f t ≤ f s := by
      rcases ht.eq_or_lt with e|e
      · rw [e]
      exact (hd _ _ hs e).le
    linarith only [hle,hr t (hs.trans_le ht)]
  have hdrop (s : ℝ) (hs : 0 < s) : g (s+1) ≤ g s := by
    apply le_of_mul_le_mul_left _ (show 0 < s+1 by linarith)
    linarith only [hr s hs,hcap (s+1) (by linarith),hd s (s+1) hs (by linarith)]
  let a := y-x
  have ha : 0 < a := sub_pos.mpr hxy
  have h : g (x+a) - g x < 0 := by
    apply spot_strict_barrier (g := fun t => g (t+a)-g t) hx
    · intro t ht
      have hp := hx.trans_le ht
      linarith only [(hg (t+a) (add_pos hp ha)).2,(hg t hp).1]
    intro t ht
    have hp := hx.trans_le ht
    have he := add_pos hp ha
    rw [show t+1+a=t+a+1 by ring]
    linarith only [hr t hp, hr (t+a) he, hd t (t+a) hp (by linarith),
      mul_le_mul_of_nonneg_left (hdrop _ he) ha.le]
  rw [show x+a = y by unfold a; ring] at h
  exact sub_neg.mp h

end Selection
