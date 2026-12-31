import Orbit11Path

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {k l m : ℕ} {α h u v d e : ℝ}

theorem orbit11_simultaneous (ha : 1 < α)
    (H : Orbit11Shape k l m u) (J : Orbit11Shape k l m v)
    (hd : Orbit11Scale k l m α h u d) (he : Orbit11Scale k l m α h v e) :
    (orbit11A k l m u d < orbit11A k l m v e ↔
      orbit11C k l m u d < orbit11C k l m v e) := by
  constructor
  · intro ht
    by_contra! hn
    have hpos := H.ordered hd.1
    have ht' := orbit11_no_exchange ha (Nat.cast_pos.mpr H.left) (Nat.cast_nonneg _)
      (Nat.cast_pos.mpr H.right) (H.score_pos d _).le (J.score_pos e _).le (J.score_pos e _).le
      hpos.2.2.le hpos.2.1.le ht.le hn (H.total d) (J.total e) (hd.2.trans he.2.symm)
    exact ht.ne ht'.1
  intro ht
  by_contra! hn
  have hpos := J.ordered he.1
  have ht' := orbit11_no_exchange ha (Nat.cast_pos.mpr J.left) (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr J.right) (J.score_pos e _).le (H.score_pos d _).le (H.score_pos d _).le
    hpos.2.2.le hpos.2.1.le hn ht.le (J.total e) (H.total d) (he.2.trans hd.2.symm)
  exact ht.ne ht'.2

theorem orbit11_path (ha : 1 < α) (hl : 0 < l)
    (H : Orbit11Shape k l m u) (J : Orbit11Shape k l m v)
    (hd : Orbit11Scale k l m α h u d) (he : Orbit11Scale k l m α h v e)
    (huv : u < v) :
    orbit11A k l m u d < orbit11A k l m v e ∧
    orbit11B k l m v e < orbit11B k l m u d ∧
    orbit11C k l m u d < orbit11C k l m v e := by
  have ht := orbit11_simultaneous ha H J hd he
  have h₁ : orbit11A k l m u d < orbit11A k l m v e := by
    rcases le_total d e with h|h
    · exact (orbit11_angle_first H J hl huv hd.1).trans_le (J.first_strict.monotone h)
    exact ht.mpr ((orbit11_angle_last H.left m hl huv hd.1).trans_le
      (J.last_strict.antitoneOn (mem_Ici.mpr he.1.le) (mem_Ici.mpr hd.1.le) h))
  have h₃ := ht.mp h₁
  refine ⟨h₁,?_,h₃⟩
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg l : 0 ≤ (l:ℝ))
  linarith only [H.total d,J.total e,mul_lt_mul_of_pos_left h₁
    (Nat.cast_pos.mpr H.left : 0 < (k:ℝ)),mul_lt_mul_of_pos_left h₃
    (Nat.cast_pos.mpr H.right : 0 < (m:ℝ))]

end Selection
