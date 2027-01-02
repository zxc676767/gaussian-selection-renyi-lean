import Run18TailFlatFilter
import Run18TailFlatDelete
import Run18TailFlatPattern
import Run18CenterLawEntropy

/-! The exact multiplicity of every finite-order minimum eventually wins the limiting integer comparison. -/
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

theorem tailflat18_support (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) (n : ℕ) :
    ∀ᶠ i in F, ∀ p : Fin (n+1) → ℝ, Orbit11Opt false (1+b i) (f i) p →
      ∃ l, Rung18Win n m l ∧ TwoPattern p 1 l := by
  filter_upwards [centerlaw18_domain hp hb hm,tailflat18_all hp hb hm n] with i hi hf
  intro p ho
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  have hmj : ∀ k, p k ≤ p j := fun k => hj k (Finset.mem_univ k)
  obtain ⟨l,hl,_,ht⟩ := tailflat18_pattern hi.1 hi.2.1 ho hmj
  obtain ⟨S,hc,he⟩ := tailflat18_delete ho.1 hl ht hmj (b i)
  exact ⟨l,hc ▸ hf S p j ho hmj he,ht⟩

theorem tailflat18_adjacent (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) (n : ℕ) [NeZero n] :
    ∀ᶠ i in F, ∀ p : Fin (n+1) → ℝ, Orbit11Opt false (1+b i) (f i) p →
      TwoPattern p 1 (rung18Index n m) ∨
      (rung18Index n m < n ∧ m = rung18Next (rung18Index n m) ∧
        TwoPattern p 1 (rung18Index n m+1)) := by
  filter_upwards [tailflat18_support hp hb hm n] with i hi
  intro p ho
  obtain ⟨l,hw,ht⟩ := hi p ho
  rcases (rung18_complete (NeZero.pos n) hp l).mp hw with e|⟨e,hl,he⟩
  · exact Or.inl (e ▸ ht)
  exact Or.inr ⟨by omega,he,e ▸ ht⟩

end Selection
