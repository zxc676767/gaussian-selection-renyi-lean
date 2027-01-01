import Upper17Three
import Upper17Smooth

noncomputable section
open Set Real
namespace Selection

variable {n : ℕ} [NeZero n] {α h : ℝ}

/-- Finiteness includes every permutation and all ties, in every finite
dimension and at every real entropy level. -/
theorem upper17_finite (ha : 1 < α) (h : ℝ) :
    {p : Fin n → ℝ | Orbit11Opt true α h p}.Finite := by
  by_cases hn : n = 3
  · subst n
    by_cases hh : h ∈ Ioo 0 (log (3:ℕ))
    · exact upper17_three_finite ha hh (upper17_rows ha hh)
    exact upper17_edge ha hh
  exact upper17_finite_ne_three ha hn h

theorem upper17_positive (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    0 < upper17Gap n α h :=
  (upper17_finite_iff ha hh).mp (upper17_finite ha h)

theorem upper17_recover (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) {d : ℕ}
    (hd : upper17Stop n α h ≤ d) :
    upper16All n α h d = {p : Fin n → ℝ | Orbit11Opt true α h p} :=
  upper17_explicit ha hh (upper17_positive ha hh) hd

end Selection