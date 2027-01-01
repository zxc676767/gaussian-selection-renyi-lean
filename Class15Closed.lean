import Class15Bridge
import Triad12WideClosed

noncomputable section
open Set Real
namespace Selection

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {r : ℕ} {α h : ℝ}

theorem class15_min (ha : 1 < α) (hcase : ¬ Open15Case n α h) :
    List12PureHyp n α h := class15_pure triad12_closed ha hcase

theorem class15_lower (ha : 1 < α) (hcase : ¬ Open15Case n α h) :
    Orbit11Opt false α h p ↔
      ∃ k m, ∃ S : Orbit11Strip false n k 0 m h,
        List12Best n α h (k+0+m) ∧
        orbit11Track k 0 m α h (1/2) = list12Endpoints α h (k+0+m) ∧
        ∃ σ : Equiv.Perm (Fin n), p = orbit11Point α h (1/2) S.1 ∘ σ :=
  list12_pure_iff (class15_min ha hcase) ha

theorem class15_support (ha : 1 < α) (hcase : ¬ Open15Case n α h) :
    List12Best n α h r ↔
      ∃ p : Fin n → ℝ, Orbit11Opt false α h p ∧ (positiveSupport p).card = r :=
  list12_pure_support (class15_min ha hcase) ha

theorem class15_values (ha : 1 < α) (hcase : ¬ Open15Case n α h) (hh : h ∈ Icc 0 (log n)) :
    ∃ m ∈ list12Values n α h, (∀ y ∈ list12Values n α h, m ≤ y) ∧
      ∀ q : Fin n → ℝ, Law q → entropy α q = h →
        ((IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q ↔ gaussianWidth q = m) ∧
        (IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} q ↔
          gaussianWidth q = list12UpperValue n α h)) :=
  list12_finite_values (class15_min ha hcase) ha hh

theorem class15_window (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p) (h3 : 2 < (positiveMasses p).card) :
    Open15Case n α h ∧ (positiveSupport p).card = 3 ∧
    ∃ x ∈ Ioc (0:ℝ) (23/12), ∃ y ∈ Ioc (0:ℝ) 4,
      0.006 < x+y ∧ x+y < 4 ∧ hess12Test x y (α-1) ≤ 0 :=
  class15_exception triad12_closed ha hp he hm h3

end Selection
