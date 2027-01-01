import Run18GroupError

/-! Every competitor that beats a one-leader law satisfies this
finite-dimensional mass and Shannon entropy inequality. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {p q u : Fin n → ℝ} {b x y : ℝ}

theorem group18_compare (hn : 2 < n) (hp : Law p) (hq : Law q)
    (hd : Disjoint (positiveSupport p) (positiveSupport q)) (hb : b ∈ Ioo (0:ℝ) 1)
    (hu : Law u) (ht : TwoMass u 1 (n-1) x y)
    (hw : gaussianWidth u ≤ gaussianWidth (mix18P b p q)) :
    (b-x)*value18L (barrier18K (n-1)) ≤ b*gaussianWidth p +
      (bin18G b-bin18G x) + group18Error (barrier18K (n-1)) := by
  have hl := (value18_sandwich hn hu ht).1
  have hr := group18_profile hp hq hd hb (value18L (barrier18K (n-1)))
  rw [value18Main] at hl
  rw [group18Error]
  linarith only [hl,hr,group18_charge hn,hw]

theorem group18_entropy (hn : 2 < n) (hp : Law p) (hq : Law q)
    (hd : Disjoint (positiveSupport p) (positiveSupport q)) (hb : b ∈ Ioo (0:ℝ) 1)
    (hu : Law u) (ht : TwoMass u 1 (n-1) x y)
    (hw : gaussianWidth u ≤ gaussianWidth (mix18P b p q)) :
    (b-x)*value18L (barrier18K (n-1)) ≤ b*(bin18Lambda*mix18H p) +
      (bin18G b-bin18G x) + group18Error (barrier18K (n-1)) := by
  exact (group18_compare hn hp hq hd hb hu ht hw).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mix18_linear hp) hb.1.le)
      le_rfl) le_rfl)

end Selection
