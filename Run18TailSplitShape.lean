import Run18TailSplitNear
import Run18TailSplitSecond
import Run18TailFlatFilter

/-! Above the upper transition all finite-order global maxima eventually have the exact multiplicities (1,1,c). -/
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

variable {c : ℕ}

def tailsplit18Shape (p : Fin (c+1+1) → ℝ) :=
  ∃ x y z, Orbit11Levels p 1 1 c x y z

theorem tailsplit18_path (hc : 1 ≤ c) (hp : 0 < m) (hh : splitgain18Threshold c < m)
    (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    ∀ᶠ i in F, ∀ p : Fin (c+1+1) → ℝ, Orbit11Opt true (1+b i) (f i) p →
      tailsplit18Shape p := by
  let B (i : ι) (z : (Fin (c+1+1) → ℝ) × Fin (c+1+1)) :=
    Orbit11Opt true (1+b i) (f i) z.1 ∧ (∀ k, z.1 k ≤ z.1 z.2) ∧
      ¬ tailsplit18Sharp (tailwidth18Y z.1 z.2 (b i))
  have hf : ∀ᶠ i in F, ∀ z, B i z → False := by
    apply tailflat18_filter
    intro G _ hG z hz
    have ht := tailsplit18_exact (P:=fun i => (z i).1) (J:=fun i => (z i).2)
      hc hp hh (hb.mono_left hG) (hm.mono_left hG)
      (hz.mono fun _ hi => ⟨hi.1,hi.2.1⟩)
    obtain ⟨i,hi,he⟩ := (hz.and ht).exists
    exact hi.2.2 he
  filter_upwards [centerlaw18_domain hp hb hm,hf] with i hi he
  intro p ho
  have hn : 3 ≤ c+1+1 := by omega
  obtain ⟨j,k,H⟩ := bandtest18_choose hn ho.1 hi.1 ho.2.1 hi.2.1
  have hs : tailsplit18Sharp (tailwidth18Y p j (b i)) :=
    Classical.byContradiction fun h => he (p,j) ⟨ho,H.tail_first,h⟩
  obtain ⟨z,hz⟩ := tailsplit18_levels hn hi.1 hi.2.1 ho H hs
  exact ⟨p j,p k,z,by simpa using hz⟩

end Selection
