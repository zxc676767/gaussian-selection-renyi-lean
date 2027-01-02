import Run18WideLowerScale
import Run18WideUpperResult
import Run18WideIndexRare

/-! Any minimizing path with positive limiting tail mass must satisfy the width inequality forced by the binary competitor. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {P : ∀ i, Fin (N i+1) → ℝ} {J : ∀ i, Fin (N i+1)}

def widelower18Path (b f : ι → ℝ) (N : ι → ℕ)
    (P : ∀ i, Fin (N i+1) → ℝ) (J : ∀ i, Fin (N i+1)) (i : ι) : Prop :=
  0 < N i ∧ Orbit11Opt false (1+b i) (f i) (P i) ∧ (∀ k, 0 < P i k) ∧
    (∀ k, P i k ≤ P i (J i))

theorem widelower18_result [F.NeBot] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, widelower18Path b f N P J i)
    (hl : 0 < s)
    (hs : Tendsto (fun i => (1-P i (J i))/centerlaw18R (b i)) F (𝓝 s))
    (hw : Tendsto (fun i => wideindex18W (N i) (centerlaw18K (b i))) F (𝓝 x)) :
    s*(√2*x+√2) ≤ 2*m := by
  obtain ⟨g,hg,hu⟩ := wideupper18_result hp hb hm
  have hr := wideindex18_rare (g:=fun i => 1-P i (J i)) hb hl hs
  have he : Tendsto (fun i => 8/√(centerlaw18K (b i))) F (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (tailcorr18_sqrt hb).const_mul 8
  have ht := hs.mul (((hw.const_mul (√2)).add hr).sub he)
  rw [sub_zero] at ht
  apply le_of_tendsto_of_tendsto ht hg
  filter_upwards [hv,hu,centerlaw18_domain hp hb hm,
    (centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi hy hh hk
  obtain ⟨hn,ho,hf,hj⟩ := hi
  exact (widelower18_scale hn hh.1 hh.2.1 ho hf hj hk).trans (hy _ _ ho)

end Selection
