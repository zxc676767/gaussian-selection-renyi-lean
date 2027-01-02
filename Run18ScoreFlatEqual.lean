import Run18ScoreFlatScale
import Run18ScoreCenterResult
import Run18TailSplitSecond
import Run18LowEndsMax

/-! The limiting uniform profile has strictly positive score margin. This upgrades its convergence to an exact two-level shape at finite order. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ} {P : ι → Fin (c+1+1) → ℝ} {I J : ι → Fin (c+1+1)}
variable {V : ι → Fin (c+1+1) → ℝ}

theorem scoreflat18_equal (hc : 1 ≤ c) (hp : 0 < m) (hl : m < splitgain18Threshold c)
    (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Orbit11Opt true (1+b i) (f i) (P i) ∧
      PriceSolution (1+b i) (f i) (P i) (V i) ∧
      BandTest18Pair (P i) (1+b i) (f i) (I i) (J i) ∧ ∀ k, 0 < P i k) :
    ∀ᶠ i in F, TwoPattern (P i) 1 (c+1) := by
  have hj := scoreflat18_scale (P:=P) (I:=I) (J:=J) hc hp hl hb hm
    (hv.mono fun _ H => ⟨H.1,H.2.2.1.tail_first,fun e => H.2.2.1.lt.ne (congrArg _ e)⟩)
  have hi : Tendsto (fun i => P i (I i)) F (𝓝 1) := by
    have hh := (centerlaw18_entropy hp hb hm).mono_right nhdsWithin_le_nhds
    have h0 : Tendsto (fun i => exp (-f i)) F (𝓝 1) := by
      simpa only [neg_zero,exp_zero] using hh.neg.rexp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
    · filter_upwards [hv,centerlaw18_domain hp hb hm] with i H hu
      exact (bandtest18_max H.1.1 hu.1 H.1.2.1 (H.2.2.2 _) H.2.2.1.tail_first).1
    filter_upwards [hv] with i H
    rw [← H.1.1.2]
    exact Finset.single_le_sum (f:=P i) (fun k _ => H.1.1.1 k) (Finset.mem_univ _)
  have ht := scorecenter18_result (V:=V) (f:=f) (J:=J) (by omega) hb hi
    (hv.mono fun _ H => ⟨H.2.1,H.2.2.1⟩) (scoreflat18_unit hc hp hl) hj
  filter_upwards [hv,ht] with i H h
  exact H.2.2.1.two_max H.2.2.2 (fun _ => H.2.2.1.unique) h

end Selection
