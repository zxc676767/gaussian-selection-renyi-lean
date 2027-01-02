import Run18TailFlatSupport
import Run18TailFlatOrbit

/-! Exact finite-order classification and uniqueness off the lower transition set in Theorem 29. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

variable {a : ℝ} {d l : ℕ} {q : Fin (n+1) → ℝ} {S : Finset (Fin n)}

def tailflat18Off (n : ℕ) (m : ℝ) :=
  ∀ r : ℕ, 0 < r → r < n → m ≠ rung18Next r

theorem tailflat18_unique [NeZero n] (hp : 0 < m) (hx : tailflat18Off n m)
    (hw : Rung18Win n m l) : l = rung18Index n m := by
  rcases (rung18_complete (NeZero.pos n) hp l).mp hw with h|⟨h,hl,he⟩
  · exact h
  exact (hx _ (rung18_first (NeZero.pos n) hp).1.1 (by omega) he).elim

theorem tailflat18_exact [NeZero n] (hp : 0 < m) (hx : tailflat18Off n m)
    (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    ∀ᶠ i in F, tailflat18Class n (1+b i) (f i) (rung18Index n m) := by
  filter_upwards [centerlaw18_domain hp hb hm,tailflat18_support hp hb hm n] with i hi hf
  apply tailflat18_class hi.1 hi.2.1 (rung18_first (NeZero.pos n) hp).1.1
  intro p ho
  obtain ⟨l,hw,ht⟩ := hf p ho
  rwa [← tailflat18_unique hp hx hw]

theorem tailflat18_tie (hr : 0 < l) (hn : l < n) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 (rung18Next l))) :
    ∀ᶠ i in F, ∀ p : Fin (n+1) → ℝ, Orbit11Opt false (1+b i) (f i) p →
      TwoPattern p 1 l ∨ TwoPattern p 1 (l+1) := by
  have hp : 0 < rung18Next l := rung18_positive hr (Nat.succ_pos l)
  filter_upwards [tailflat18_support hp hb hm n] with i hi
  intro p ho
  obtain ⟨j,hw,ht⟩ := hi p ho
  rcases (rung18_at hr hn j).mp hw with rfl|rfl
  · exact Or.inl ht
  exact Or.inr ht

end Selection
