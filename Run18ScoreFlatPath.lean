import Run18ScoreFlatEqual
import Run18TailFlatFilter

/-! A single path limit controls every maximizing law, including ties among optimizers. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

theorem scoreflat18_path (hc : 1 ≤ c) (hp : 0 < m) (hl : m < splitgain18Threshold c)
    (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    ∀ᶠ i in F, ∀ p : Fin (c+1+1) → ℝ, Orbit11Opt true (1+b i) (f i) p →
      TwoPattern p 1 (c+1) := by
  let B (i : ι) (z : (Fin (c+1+1) → ℝ) × (Fin (c+1+1) → ℝ) × Fin (c+1+1) × Fin (c+1+1)) :=
    Orbit11Opt true (1+b i) (f i) z.1 ∧ PriceSolution (1+b i) (f i) z.1 z.2.1 ∧
      BandTest18Pair z.1 (1+b i) (f i) z.2.2.1 z.2.2.2 ∧
      (∀ k, 0 < z.1 k) ∧ ¬ TwoPattern z.1 1 (c+1)
  have hf : ∀ᶠ i in F, ∀ z, B i z → False := by
    apply tailflat18_filter
    intro G _ hG z hz
    have ht := scoreflat18_equal (P:=fun i => (z i).1) (V:=fun i => (z i).2.1)
      (I:=fun i => (z i).2.2.1) (J:=fun i => (z i).2.2.2)
      hc hp hl (hb.mono_left hG) (hm.mono_left hG)
      (hz.mono fun _ H => ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1⟩)
    obtain ⟨i,hi,he⟩ := (hz.and ht).exists
    exact hi.2.2.2.2 he
  filter_upwards [centerlaw18_domain hp hb hm,hf] with i H h
  intro p ho
  have hn : 3 ≤ c+1+1 := by omega
  obtain ⟨j,k,hk⟩ := bandtest18_choose hn ho.1 H.1 ho.2.1 H.2.1
  obtain ⟨v,hs,hp'⟩ := max_solution H.1 H.2.1.1 (lowends18_entropy hn H.2.1).2
    ho.1 ho.2.1 ho.2.2
  by_contra hw
  exact h (p,v,j,k) ⟨ho,hs,hk,hp',hw⟩

end Selection
