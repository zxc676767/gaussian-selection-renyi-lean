import Run18PeakSeparateMax
import Run18OrderMaxOptions

/-! At a split maximizer, the scaled second mass cannot converge to a point strictly between zero and one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ} {P : ι → Fin (c+1+1) → ℝ} {I J : ι → Fin (c+1+1)}

def peaksep18Data (p : Fin (c+1+1) → ℝ) (u h : ℝ) (i j : Fin (c+1+1)) :=
  Orbit11Opt true (1+u) h p ∧ tailsplit18Shape p ∧ BandTest18Pair p (1+u) h i j

theorem peaksep18_exclude [F.NeBot] (hc : 1 ≤ c) (hp : 0 < m)
    (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, peaksep18Data (P i) (b i) (f i) (I i) (J i))
    (hd : t ∈ Ioo 0 1)
    (ht : Tendsto (fun i => P i (J i) / centerlaw18R (b i)) F (𝓝 t)) : False := by
  have hn : 3 ≤ c+1+1 := by omega
  let V (i : ι) := Classical.epsilon (fun v => PriceSolution (1+b i) (f i) (P i) v)
  have hs : ∀ᶠ i in F, PriceSolution (1+b i) (f i) (P i) (V i) ∧
      BandTest18Pair (P i) (1+b i) (f i) (I i) (J i) ∧ ∀ k, 0 < P i k := by
    filter_upwards [hv,centerlaw18_domain hp hb hm] with i H hu
    obtain ⟨v,hv',hf⟩ := max_solution hu.1 hu.2.1.1 (lowends18_entropy hn hu.2.1).2
      H.1.1 H.1.2.1 H.1.2.2
    exact ⟨Classical.epsilon_spec ⟨v,hv'⟩,H.2.2,hf⟩
  have hi : Tendsto (fun i => P i (I i)) F (𝓝 1) := by
    have hh := (centerlaw18_entropy hp hb hm).mono_right nhdsWithin_le_nhds
    have h0 : Tendsto (fun i => exp (-f i)) F (𝓝 1) := by
      simpa only [neg_zero,exp_zero] using hh.neg.rexp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
    · filter_upwards [hv,centerlaw18_domain hp hb hm] with i H hu
      exact (bandtest18_max H.1.1 hu.1 H.1.2.1 (H.2.2.pos.trans H.2.2.lt) H.2.2.tail_first).1
    filter_upwards [hv] with i H
    rw [← H.1.1.2]
    exact Finset.single_le_sum (f:=P i) (fun k _ => H.1.1.1 k) (Finset.mem_univ _)
  have he := scorecenter18_result (V:=V) (f:=f) (J:=J) hn hb hi
    (hs.mono fun _ H => ⟨H.1,H.2.1⟩) hd ht
  obtain ⟨i,H,H',h⟩ := (hv.and (hs.and he)).exists
  exact ordmax18_not H.2.1 (H.2.2.two_max H'.2.2 (fun _ => H.2.2.unique) h)

end Selection
