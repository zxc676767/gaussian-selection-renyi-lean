import Tail18Gap
import Tail18Model
import Tail18Effective

/-! Uniform classification outside exponentially short initial pieces of
the entropy bands. The theorem counts labeled laws in the last band. -/
noncomputable section
open Real Set
namespace Selection

variable {n j : ℕ} [NeZero n] {a h : ℝ}

theorem tail18_bands (hj : 0 < j) (hn : j < n) (ha : 1 < a)
    (hs : (a-1)*(1+log n) ≤ 1/400)
    (hh : log j + tail18Gap n (a-1) ≤ h)
    (hu : h ≤ log ((j:ℝ)+1)) (ht : h < log n) :
    (j+1 < n → ∀ p : Fin n → ℝ, Orbit11Opt true a h p →
      ∃ x y z, Orbit11Levels p j 1 (n-j-1) x y z ∧
        z < tail18Radius (a-1)/(n:ℝ)^2 ∧ tail18Radius (a-1)/(n:ℝ)^2 ≤ y) ∧
    (j+1 = n →
      {p : Fin n → ℝ | Orbit11Opt true a h p} = range (tail18Law n a h) ∧
      {p : Fin n → ℝ | Orbit11Opt false a h p} = range (full18Law n a h) ∧
      {p : Fin n → ℝ | Orbit11Opt true a h p}.ncard = n ∧
      {p : Fin n → ℝ | Orbit11Opt false a h p}.ncard = n) := by
  have hn' : 1 < n := by omega
  obtain ⟨_,hc,he,hd⟩ := tail18_log_scale hn' (sub_pos.mpr ha) hs
  have hl := ((tail18_exponential hj hn ha hs).1.trans_le hh).le
  have hsm : (n:ℝ)*exp (-tail18Depth n (a-1)) < 1 := by linarith only [hd]
  constructor
  · intro hlt p ho
    have hd' : tail18Radius (a-1)/(n:ℝ)^2 = exp (-tail18Depth n (a-1)) := by
      have hpos : 0 < (n:ℝ) := Nat.cast_pos.mpr (hj.trans hn)
      rw [pow_two,← div_div]
      rw [← he,mul_div_cancel_left₀ _ hpos.ne']
    rw [hd']
    exact tail18_shape ha hj hlt hc hsm hl hu ho
  intro heq
  have H : Tail18Last n a h (tail18Depth n (a-1)) := by
    refine ⟨hn',ha,hc,hsm,?_,ht⟩
    rwa [show n-j=1 by omega, show j=n-1 by omega] at hl
  exact H.both

end Selection

