import Run18GroupLimit
import Run18GroupScreen
import Run18GroupPair

/-! Uniform collapse of the entropy in a leading block. No
a priori bound on the size of the block or a fixed entropy level
is used. The complementary law is only controlled by a power sum. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def Group18Test (k a R T δ : ℝ) : Prop :=
  ∀ {n : ℕ} [NeZero n], 2 < n → barrier18K (n-1) = k →
  ∀ {p q : Fin n → ℝ} {b : ℝ}, Law p → Law q →
  Disjoint (positiveSupport p) (positiveSupport q) → b ∈ Ioo (0:ℝ) 1 →
  1 < a → Orbit11Opt true a (entropy a (mix18P b p q)) (mix18P b p q) →
  entropy a (mix18P b p q) ∈ Ioo 0 (log n) →
  0 ≤ R → Group18Bound p R → group18Tail a b q ≤ T →
  b*mix18H p < δ

theorem group18_uniform {ι : Type*} {l : Filter ι} {a k R T : ι → ℝ} {L : ℝ}
    (hk : Tendsto k l atTop) (ha : Tendsto a l (𝓝 1))
    (hL : Tendsto (fun j => (a j-1)*k j) l (𝓝 L)) (hl : bin18Lambda < L)
    (hR : Tendsto (fun j => (a j-1)*R j) l (𝓝 0))
    (hT : Tendsto (fun j => T j*k j) l (𝓝 0)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ j in l, Group18Test (k j) (a j) (R j) (T j) δ := by
  filter_upwards [group18_separate hk ha hL hl hR hT hd,hk.eventually group18_eventually]
    with j hj hw
  intro n inst hn he p q b hp hq hdis hb ho hm h₀ h₁ hr ht
  have hv : group18Width n (barrier18Z (k j)) = group18Scale (k j) := by
    rw [group18Width,he,group18Scale]
  have h := group18_winner hn hp hq hdis hb ho hm h₀ h₁ hr (barrier18_z_pos (k j))
    (hw.le.trans_eq hv.symm)
  rw [hv,he] at h
  exact lt_of_not_ge fun hf => not_lt_of_ge h (hj _ _ hf ht)

theorem Group18Test.exclude {n : ℕ} [NeZero n] {k a R T δ : ℝ}
    (hs : Group18Test k a R T δ) (hn : 2 < n) (he : barrier18K (n-1) = k)
    {p q : Fin n → ℝ} {b : ℝ} (hp : Law p) (hq : Law q)
    (hd : Disjoint (positiveSupport p) (positiveSupport q)) (hb : b ∈ Ioo (0:ℝ) 1)
    (ha : 1 < a) (hm : Orbit11Opt true a (entropy a (mix18P b p q)) (mix18P b p q))
    (h₀ : entropy a (mix18P b p q) ∈ Ioo 0 (log n))
    (hR : 0 ≤ R) (hr : Group18Bound p R) (ht : group18Tail a b q ≤ T)
    {i j : Fin n} (hne : i ≠ j) (hi : δ ≤ b*p i) (hj : δ ≤ b*p j) : False :=
  not_lt_of_ge (group18_weighted hp hne hb.1.le hi hj)
    (hs hn he hp hq hd hb ha hm h₀ hR hr ht)

end Selection
