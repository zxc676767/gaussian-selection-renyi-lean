import Run18ForcedPair

/-! For a zero target exponent retain strictness. The same entropy
pair forces an actual reversal in every dimension above the bound. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {b c ε : ℝ} {n : ℕ} [NeZero n]

theorem forced18_jump (s : Bool) (hb : 0 < b) (hc : 0 ≤ c)
    (hn : n ∈ forced18Fixed b c) :
    Jump18Reversal s n (1+b) := by
  obtain ⟨_,_,hx,hxy,hy,h⟩ := hn
  refine ⟨rare18H b,⟨hx.le,hxy.le.trans hy⟩,drop18H,⟨hx.le.trans hxy.le,hy⟩,hxy,?_⟩
  have hall (p q : Fin n → ℝ) (hp : Orbit11Opt false (1+b) (rare18H b) p)
      (hq : Orbit11Opt false (1+b) drop18H q) :
      (positiveSupport q).card < (positiveSupport p).card := by
    have he : exp (c/(2*b)) < drop18Ratio p q := h p q hp hq
    have hu := (one_le_exp_iff.mpr (div_nonneg hc (by positivity))).trans_lt he
    have hpos : (0:ℝ) < (positiveSupport q).card := Nat.cast_pos.mpr (support_pos hq.1)
    rw [drop18Ratio,lt_div_iff₀ hpos,one_mul] at hu
    exact Nat.cast_lt.mp hu
  cases s
  · obtain ⟨p,q,hp,hq,_⟩ := drop18_realized hb hx hxy hy
    exact ⟨p,q,hp,hq,hall p q hp hq⟩
  exact fun p q hp hq => hall p q hp hq

omit [NeZero n] in
theorem forced18_after {t : ℝ} (ht : floor18Z < t) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ (n : ℕ) [NeZero n], t ≤ floor18U n b →
      ∀ s, Jump18Reversal s n (1+b) := by
  let ε := (min t dagger18Z - floor18Z)/3
  have he : 0 < ε := div_pos (sub_pos.mpr (lt_min ht dagger18_point.bounds.1)) (by norm_num)
  have he' : floor18Z+0+3*ε = min t dagger18Z := by unfold ε;ring
  filter_upwards [drop18_ready he] with b hb
  intro n hz hn s
  have hc : 1 < n := by
    by_contra! h
    have hi : n = 1 := le_antisymm h (NeZero.pos n)
    rw [hi,floor18U,Nat.cast_one,log_one,mul_zero] at hn
    exact (floor18_z_pos.trans ht).not_le hn
  exact forced18_jump s hb.pos le_rfl (hb.force le_rfl
    (he'.trans_le (min_le_right _ _)) hc (he'.trans_le ((min_le_left _ _).trans hn)))

end Selection
