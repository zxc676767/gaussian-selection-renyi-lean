import Node12Final
import List12Pure

noncomputable section
open Set Real
namespace Selection

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {r : ℕ} {α h : ℝ}

theorem node12_pure (han : Node12Analytic) (hnum : Node12Rounding) (ha : 1 < α) :
    List12PureHyp n α h := fun _ hp he hm => node12_global han hnum ha hp he hm

theorem node12_value (han : Node12Analytic) (hnum : Node12Rounding)
    (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    IsLeast (↑(list12Values n α h) : Set ℝ) (orbit11Answer false n α h) :=
  list12_pure_value (node12_pure han hnum ha) ha hh

theorem node12_support (han : Node12Analytic) (hnum : Node12Rounding) (ha : 1 < α) :
    List12Best n α h r ↔
      ∃ p : Fin n → ℝ, Orbit11Opt false α h p ∧ (positiveSupport p).card = r :=
  list12_pure_support (node12_pure han hnum ha) ha

theorem node12_distribution (han : Node12Analytic) (hnum : Node12Rounding)
    (ha : 1 < α) :
    Orbit11Opt false α h p ↔
      ∃ k m, ∃ S : Orbit11Strip false n k 0 m h,
        List12Best n α h (k+0+m) ∧
        orbit11Track k 0 m α h (1/2) = list12Endpoints α h (k+0+m) ∧
        ∃ σ : Equiv.Perm (Fin n), p = orbit11Point α h (1/2) S.1 ∘ σ :=
  list12_pure_iff (node12_pure han hnum ha) ha

end Selection
