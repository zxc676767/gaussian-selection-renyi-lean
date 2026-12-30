import Box8Finite
import Box8Window
import Gap9Rank

noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} [NeZero n] {p v : Fin n → ℝ} {α h : ℝ}

theorem box8_bound (hc : Box8Case α h p v)
    (hu : 2 < (positiveMasses p).card) :
    n ≤ 1 + rankN (gap9Radius (α-1)) ∧ n ≤ 1 + rankN 54773 ∧
      (1/70 ≤ α-1 → (n:ℝ) ≤ 1 + rankElementary 14.5) := by
  obtain ⟨hb,_,_,_,_,hf,hs,_,_,_,hm⟩ := hc
  have hp : 0 < α-1 := by linarith only [hb]
  have hloc : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  have ha : 1 < α := sub_pos.mp hp
  have hn := hs.gap9_min_exception ha hloc (box8_exception hu)
  rw [support_all_iff.mp hf] at hn
  have hr : gap9Radius (α-1) ≤ 54773 := by
    rw [gap9Radius,Real.sqrt_le_iff]
    exact ⟨by norm_num,(div_le_iff₀ hp).mpr (by linarith only [hb])⟩
  refine ⟨hn,hn.trans (Nat.add_le_add_left ?_ _),fun hx => ?_⟩
  · rcases rankN_exact (gap9Radius (α-1)) with he|⟨hj,hh⟩
    · rw [he];exact Nat.zero_le _
    exact rankN_test hj (hh.trans hr)
  · have hh : (n:ℝ) ≤ 1 + (rankN (gap9Radius (α-1)):ℝ) := by exact_mod_cast hn
    linarith only [hh,gap9_radius_bound (β := α-1) hx]

/-- Necessity and sufficiency for the global two-level assertion,
with an absolute bound on the dimensions in the second statement. -/
theorem gaussian_box8_iff :
    (∀ {m : ℕ} [NeZero m] {q : Fin m → ℝ} {a b : ℝ}, 1 < a → Law q → entropy a q = b →
      IsMinOn gaussianWidth {x | Law x ∧ entropy a x = b} q →
      (positiveMasses q).card ≤ 2) ↔
    (∀ {m : ℕ} [NeZero m] {q w : Fin m → ℝ} {a b : ℝ},
      m ≤ 1 + rankN 54773 →
      (1/70 ≤ a-1 → (m:ℝ) ≤ 1 + rankElementary 14.5) →
      Box8Case a b q w → (positiveMasses q).card ≤ 2) := by
  constructor
  · intro h m _ q w a b _ _ hc
    obtain ⟨hb,_,_,_,_,_,hs,_,_,_,hm⟩ := hc
    exact h (by linarith only [hb] : 1 < a) hs.law hs.level hm
  intro h m _ q a b ha hq he hm
  rcases gaussian_box8_finite ha hq he hm with ht|⟨l,hl,r,w,_,hc,hu⟩
  · exact ht
  letI : NeZero l := hl
  obtain ⟨_,hn,hh⟩ := box8_bound hc hu
  exact False.elim (not_lt_of_ge (h hn hh hc) hu)

end Selection
