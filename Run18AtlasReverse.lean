import Run18AtlasPair

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n d : ℕ} [NeZero n] [NeZero d] {b x y : ℝ}

theorem atlas18_reverse (strict : Bool) (hb : 0 < b) (hc : atlas18Base b ≤ d)
    (hd : d ≤ n) :
    Jump18Reversal strict n (1+b) ↔ Jump18Reversal strict d (1+b) := by
  have h₀ : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hh := log_le_log h₀ (Nat.cast_le.mpr hd)
  constructor
  · rintro ⟨x,hx,y,hy,hxy,hr⟩
    have he : exp y < (d:ℝ) := (Nat.le_ceil _).trans_lt
      (Nat.cast_lt.mpr ((atlas18_return strict hb hx hy hxy hr).trans_le hc))
    have hl := ((lt_log_iff_exp_lt h₀).mpr he).le
    have h1 := (show x ∈ Icc 0 (log d) from ⟨hx.1,hxy.le.trans hl⟩)
    have h2 := (show y ∈ Icc 0 (log d) from ⟨hy.1,hl⟩)
    exact ⟨x,h1,y,h2,hxy,(atlas18_pair strict hb hc hd h1 h2).mp hr⟩
  rintro ⟨x,hx,y,hy,hxy,hr⟩
  exact ⟨x,⟨hx.1,hx.2.trans hh⟩,y,⟨hy.1,hy.2.trans hh⟩,hxy,
    (atlas18_pair strict hb hc hd hx hy).mpr hr⟩

theorem atlas18_first (strict : Bool) (hb : 0 < b)
    (hn : Jump18Reversal strict n (1+b)) :
    ∃ i, i+1 ≤ atlas18Base b ∧ i+1 ≤ n ∧ IsLeast (Jump18Dims strict (1+b)) i := by
  have ha : 1 < 1+b := by linarith only [hb]
  have hpos := NeZero.pos n
  have he : n-1+1 = n := by omega
  rcases jump18_first strict ha le_rfl with ⟨_,h⟩|⟨i,_,_,_,h⟩
  · apply False.elim
    apply h (n-1)
    simpa only [he] using hn
  have hi := h.2 (show n-1 ∈ Jump18Dims strict (1+b) by
    change Jump18Reversal strict (n-1+1) (1+b)
    simpa only [he] using hn)
  refine ⟨i,?_,by omega,h⟩
  let k := atlas18Base b
  have hk : 1 ≤ k := (atlas18_bounds hb).1
  by_cases hkn : n ≤ k
  · exact (show i+1 ≤ n by omega).trans hkn
  letI : NeZero k := ⟨by omega⟩
  have hr := (atlas18_reverse strict hb (le_refl k) (le_of_not_ge hkn)).mp hn
  have he' : k-1+1 = k := by omega
  have hu := h.2 (show k-1 ∈ Jump18Dims strict (1+b) by
    change Jump18Reversal strict (k-1+1) (1+b)
    simpa only [he'] using hr)
  change i+1 ≤ k
  omega

end Selection
