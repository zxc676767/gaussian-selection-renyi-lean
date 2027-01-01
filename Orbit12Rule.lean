import Orbit12Integral

/-! Recover every tied support, using only the two cuts at its
own width and at the previous support. This includes an exact
decision on every order and dimension without tie-breaking. -/
noncomputable section
open Real Set
namespace Selection

variable {n k : ℕ} [NeZero n] {α w h : ℝ} {p : Fin n → ℝ}

def Orbit12Size (n : ℕ) [NeZero n] (α w : ℝ) (k : ℕ) :=
  ∃ p : Fin n → ℝ, Orbit12Winner false α w p ∧ (positiveSupport p).card = k

theorem orbit12_reach (hk : 0 < k) (hp : Law p) (hc : (positiveSupport p).card ≤ k) :
    gaussianWidth p ≤ orbit11UniformWidth k := by
  letI : NeZero k := ⟨hk.ne'⟩
  obtain ⟨q,hq,he⟩ := rank_copy hp hc
  rw [he.width_eq hp hq,←orbit12_top_uniform]
  exact (orbit12_top hq).2

theorem orbit12_full_size (ha : 1 < α) (hk : 0 < k)
    (hw : w ∈ Icc 0 (orbit11UniformWidth (k+1))) :
    Orbit12Size (k+1) α w (k+1) ↔ orbit11UniformWidth k < w ∨ α ≤ orbit12Cut (k+1) k w := by
  have ht : Orbit12Side true (k+1) k α w ↔ Orbit12Size (k+1) α w (k+1) := by
    constructor
    · rintro ⟨p,hp,hc⟩
      change k < (positiveSupport p).card at hc
      have hs : (positiveSupport p).card ≤ k+1 := by
        simpa using (positiveSupport p).card_le_univ
      exact ⟨p,hp,by omega⟩
    rintro ⟨p,hp,hs⟩
    exact ⟨p,hp,(Nat.lt_succ_self k).trans_eq hs.symm⟩
  rw [←ht]
  rcases lt_or_ge (orbit11UniformWidth k) w with h|h
  · refine iff_of_true ?_ (Or.inl h)
    obtain ⟨p,hp⟩ := orbit12_attained false ha (orbit12_low_top (k+1) hw)
    exact ⟨p,hp,lt_of_not_ge fun hc => h.not_le (hp.2.1.ge.trans (orbit12_reach hk hp.1 hc))⟩
  rw [orbit12_cut_big hk (Nat.le_succ k) ⟨hw.1,h⟩ ha,or_iff_right (not_lt.mpr h)]

theorem orbit12_size_rule (ha : 1 < α) (hk : 0 < k) (hn : k+1 ≤ n) (hw : 0 ≤ w) :
    Orbit12Size n α w (k+1) ↔
      w ≤ orbit11UniformWidth (k+1) ∧ orbit12Cut n (k+1) w ≤ α ∧
      (orbit11UniformWidth k < w ∨ α ≤ orbit12Cut (k+1) k w) := by
  have hk' := Nat.succ_pos k
  constructor
  · rintro ⟨p,hp,hc⟩
    have hw' : w ∈ Icc 0 (orbit11UniformWidth (k+1)) :=
      ⟨hw,hp.2.1.ge.trans (orbit12_reach hk' hp.1 hc.le)⟩
    obtain ⟨q,hq,hs⟩ := orbit12_restrict ha hn hp hc.le
    exact ⟨hw'.2,(orbit12_cut_small hk' hn hw' ha).mp ⟨p,hp,hc.le⟩,
      (orbit12_full_size ha hk hw').mp ⟨q,hq,hs.trans hc⟩⟩
  rintro ⟨h0,h1,h2⟩
  have hw' : w ∈ Icc 0 (orbit11UniformWidth (k+1)) := ⟨hw,h0⟩
  obtain ⟨q,hq,hs⟩ := (orbit12_full_size ha hk hw').mpr h2
  have he := (orbit12_low_eq ha hn hw').mpr ((orbit12_cut_small hk' hn hw' ha).mpr h1)
  obtain ⟨p,hp,hc⟩ := orbit12_pad ha hn hw' he hq
  exact ⟨p,hp,hc.trans hs⟩

theorem list12_cut_rule (ha : 1 < α) (hk : 0 < k) (hn : k+1 ≤ n)
    (hh : h ∈ Icc 0 (log n)) :
    List12Win n α h (k+1) ↔
      let w := orbit11Answer false n α h
      w ≤ orbit11UniformWidth (k+1) ∧ orbit12Cut n (k+1) w ≤ α ∧
      (orbit11UniformWidth k < w ∨ α ≤ orbit12Cut (k+1) k w) := by
  obtain ⟨p,hp⟩ := orbit11_min_achieved ha hh
  have hw : orbit11Answer false n α h ∈ Icc 0 (orbit12Top n) := by
    rw [hp.width12 ha];exact orbit12_top hp.1
  dsimp only
  rw [←orbit12_size_rule ha hk hn hw.1,Orbit12Size,orbit12_max_entropy_sizes ha hw,
    orbit12_left false ha hh]

end Selection
