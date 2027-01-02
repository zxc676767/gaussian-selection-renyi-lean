import Run18TailTransferExact
import Run18FillCard

/-! Passing to the limit with a prescribed set of equal tail labels. -/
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

theorem tailflat18_cont (S : Finset (Fin n)) (ht : Tendsto g F (𝓝 m)) :
    Tendsto (fun i => fill18Pad (g i) S) F (𝓝 (fill18Pad m S)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  by_cases hk : k ∈ S
  · simpa only [fill18Pad,if_pos hk] using ht.div_const (S.card:ℝ)
  simp only [fill18Pad,if_neg hk]
  exact tendsto_const_nhds

theorem tailflat18_fixed [F.NeBot] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Orbit11Opt false (1+b i) (f i) (P i) ∧
      (∀ k, P i k ≤ P i (J i)) ∧ tailwidth18Y (P i) (J i) (b i) =
        fill18Pad ((1-P i (J i))/centerlaw18R (b i)) S) :
    Rung18Win n m S.card := by
  have ht := tailmass18_limit (P:=P) (J:=J) hp hb hm
    (hv.mono fun _ hi => ⟨hi.1.1,hi.1.2.1,hi.2.1⟩)
  have hy : Tendsto (fun i => tailwidth18Y (P i) (J i) (b i)) F (𝓝 (fill18Pad m S)) :=
    (tailflat18_cont S ht).congr' (hv.mono fun _ hi => hi.2.2.symm)
  obtain ⟨hs,ho⟩ := tailpass18_exact (P:=P) (J:=J) (upper:=false) hp hb hm
    (hv.mono fun _ hi => ⟨hi.1,hi.2.1⟩) hy
  simpa only [fill18_support hp] using fill18_necessary hp hs ho

end Selection
