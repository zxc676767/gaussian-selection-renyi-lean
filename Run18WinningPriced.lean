import Run18WinningBootstrap

/-! The logarithmic rate from the multiplier limit. No limit for the
power of the disappearing mass is imposed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {ι : Type*} {F : Filter ι} {x t a z d b : ι → ℝ} {A c q v : ℝ}

theorem winning18_priced (j m : ℕ) (hb : Tendsto b F (𝓝 0))
    (hp : ∀ᶠ i in F, 0 < b i) (hc : 0 < c) (ht : Tendsto (fun i => b i*t i) F (𝓝 c))
    (ha : Tendsto a F (𝓝 A)) (hA : 0 < A) (hd : Tendsto d F (𝓝 v))
    (hd' : ∀ᶠ i in F, 0 ≤ d i) (hz : ∀ᶠ i in F, z i = winning18V j m (d i) (x i))
    (hq : q < 1) (hq' : ∀ᶠ i in F, (z i)^(b i) ≤ q)
    (he : ∀ᶠ i in F, x i = t i*((a i)^(b i)-(z i)^(b i))) :
    Tendsto (fun i => (z i)^(b i)) F (𝓝 0) ∧
    Tendsto (fun i => b i*x i) F (𝓝 c) ∧
    Tendsto (fun i => (b i)^2 * log (z i)) F
      (𝓝 (-(winning18C ((j:ℝ)+1))*c^2)) := by
  have h1 := winning18_head ha hA hb
  have hl := winning18_coarse hq hc ht h1 hq' he
  have h0 := winning18_fast j m hb hp (half_pos (mul_pos hc (sub_pos.mpr hq))) hl hd hd' hz
  have hx : Tendsto (fun i => b i*x i) F (𝓝 c) := by
    have hu := ht.mul (h1.sub h0)
    rw [sub_zero,mul_one] at hu
    refine hu.congr' ?_
    filter_upwards [he] with i hi
    rw [hi,mul_assoc]
  refine ⟨h0,hx,(winning18_rate j m hb hp hc hx hd hd').congr' ?_⟩
  filter_upwards [hz] with i hi
  rw [hi]

end Selection
