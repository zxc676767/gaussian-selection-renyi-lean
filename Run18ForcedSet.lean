import Run18DropResult
import Jump18First

/-! All choices of two minimizing laws. There are three quantifiers
over entropy pairs and dimensions, with a common exponential threshold. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def Forced18At (strict : Bool) (n : ℕ) [NeZero n] (b c x y : ℝ) : Prop :=
  0 < x ∧ x < y ∧ y ≤ log n ∧
  ∀ p q : Fin n → ℝ, Orbit11Opt false (1+b) x p → Orbit11Opt false (1+b) y q →
    Orbit12Rel strict (exp (c/(2*b))) (drop18Ratio p q)

def forced18Fixed (b c : ℝ) : Set ℕ :=
  {n | 1 < n ∧ ∃ hz : NeZero n, @Forced18At true n hz b c (rare18H b) drop18H}

def forced18Dims (strict : Bool) (b c : ℝ) : Set ℕ :=
  {n | 1 < n ∧ ∃ hz : NeZero n, ∃ x y, @Forced18At strict n hz b c x y}

def forced18Tail (s : Set ℕ) : Set ℕ := {n | ∀ m ≥ n, m ∈ s}

variable {n : ℕ} {b c : ℝ}

theorem forced18_incl (hb : 0 < b) :
    forced18Fixed b c ⊆ forced18Dims true b c ∧
    forced18Dims true b c ⊆ forced18Dims false b c ∧
    forced18Dims false b c ⊆ drop18Dims b c := by
  refine ⟨?_,?_,?_⟩
  · rintro m ⟨hm,hz,h⟩
    exact ⟨hm,hz,_,_,h⟩
  · rintro m ⟨hm,hz,x,y,hx,hy,hu,ha⟩
    exact ⟨hm,hz,x,y,hx,hy,hu,fun p q hp hq => (show exp (c/(2*b)) < drop18Ratio p q
      from ha p q hp hq).le⟩
  rintro m ⟨hm,hz,x,y,hx,hy,hu,ha⟩
  letI : NeZero m := hz
  obtain ⟨p,q,hp,hq,hr⟩ := drop18_realized hb hx hy hu
  exact ⟨hm,hz,_,hr,ha p q hp hq⟩

theorem forced18_tail (s : Set ℕ) : forced18Tail s ⊆ s :=
  fun n h => h n le_rfl

end Selection
