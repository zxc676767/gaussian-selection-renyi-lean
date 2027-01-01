import Run18RayLaw
import Run18GroupPower
import Run18GroupTangent
import Run18GroupRemove

/-! A sufficient reason to rule out an arbitrary leading block.
The law on its complement need not be uniform. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def group18Tail {n : ℕ} (a b : ℝ) (q : Fin n → ℝ) :=
  (1-b)^a * (∑ i, q i^a) / (a*b^(a-1))

def group18Width (n : ℕ) (t : ℝ) := value18L (barrier18K (n-1)) - t

variable {n : ℕ} [NeZero n] {p q u : Fin n → ℝ} {a b x y t R : ℝ}

theorem group18_screen (hn : 2 < n) (hp : Law p) (hq : Law q)
    (hd : Disjoint (positiveSupport p) (positiveSupport q)) (hb : b ∈ Ioo (0:ℝ) 1)
    (hu : Law u) (ht : TwoMass u 1 (n-1) x y)
    (ha : 1 < a) (hh : entropy a (mix18P b p q) ≤ entropy a u)
    (hw : gaussianWidth u ≤ gaussianWidth (mix18P b p q))
    (hR : 0 ≤ R) (hr : Group18Bound p R)
    (hz : 0 ≤ t) (hl : 0 ≤ group18Width n t) :
    (group18Slope a R * group18Width n t - bin18Lambda) * (b*mix18H p) ≤
      group18Tail a b q * group18Width n t + group18Error (barrier18K (n-1)) +
        clip10U t := by
  have h₁ := group18_match hp hq hd hb ha hu ht hh
  have h₂ := group18_scalar ht.px.le hb.1 ha hR (group18_sum hp hr ha) h₁
  have h₃ := group18_remove hn hp hq hd hb hu ht hw hz (sub_nonneg.mp hl)
  have h₄ := (mul_le_mul_of_nonneg_right h₂ hl).trans h₃
  unfold group18Tail
  linarith only [h₄]

theorem group18_winner (hn : 2 < n) (hp : Law p) (hq : Law q)
    (hd : Disjoint (positiveSupport p) (positiveSupport q)) (hb : b ∈ Ioo (0:ℝ) 1)
    (ha : 1 < a) (hm : Orbit11Opt true a (entropy a (mix18P b p q)) (mix18P b p q))
    (h₀ : entropy a (mix18P b p q) ∈ Ioo 0 (log n))
    (hR : 0 ≤ R) (hr : Group18Bound p R)
    (hz : 0 ≤ t) (hl : 0 ≤ group18Width n t) :
    (group18Slope a R * group18Width n t - bin18Lambda) * (b*mix18H p) ≤
      group18Tail a b q * group18Width n t + group18Error (barrier18K (n-1)) +
        clip10U t := by
  obtain ⟨v,hv,he,x,y,hx⟩ := ray18_realize ha h₀
  exact group18_screen hn hp hq hd hb hv hx ha he.ge
    (isMaxOn_iff.mp hm.2.2 v ⟨hv,he⟩) hR hr hz hl

end Selection
