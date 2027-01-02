import Run18CenterLawEntropy
import Run18CenterLawConverse

/-! Exact inverse for all bounded converging inputs.
This supplies actual entropy paths at every positive limiting mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b f g : ι → ℝ} {m u h : ℝ}

def centerlaw18H (u m : ℝ) :=
  -log (1-m*(centerlaw18D u*centerlaw18R u))/u

theorem centerlaw18_inverse (hu : 0 < u) (hd : 0 < centerlaw18D u)
    (hl : m*(centerlaw18D u*centerlaw18R u) < 1) :
    centerlaw18M u (centerlaw18H u m) = m := by
  have he : u*centerlaw18H u m = -log (1-m*(centerlaw18D u*centerlaw18R u)) := by
    rw [centerlaw18H,mul_div_cancel₀ _ hu.ne']
  rw [centerlaw18M,he,neg_neg,exp_log (sub_pos.mpr hl),sub_sub_cancel,
    mul_div_cancel_right₀ _ (mul_pos hd (centerlaw18_radius u)).ne']

theorem centerlaw18_paths (hb : Tendsto b F (𝓝[>] 0)) (hg : Tendsto g F (𝓝 m)) :
    ∀ᶠ i in F, centerlaw18M (b i) (centerlaw18H (b i) (g i)) = g i := by
  have ht := hg.mul ((centerlaw18_d hb).mul (centerlaw18_zero hb))
  rw [mul_zero,mul_zero] at ht
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,centerlaw18_d_pos hb,
    ht.eventually (gt_mem_nhds zero_lt_one)] with i hi hd hl
  exact centerlaw18_inverse hi hd hl

theorem centerlaw18_realize (hb : Tendsto b F (𝓝[>] 0)) (hg : Tendsto g F (𝓝 m)) :
    ∀ᶠ i in F, ∃! h, centerlaw18M (b i) h = g i := by
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,centerlaw18_d_pos hb,
    centerlaw18_paths hb hg] with i hi hd he
  exact ⟨_,he,fun _ hh => (centerlaw18_mono hi hd).injective (hh.trans he.symm)⟩

theorem centerlaw18_path (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto g F (𝓝 m)) :
    (∀ᶠ i in F, centerlaw18M (b i) (centerlaw18H (b i) (g i)) = g i) ∧
      Tendsto (fun i => centerlaw18H (b i) (g i)) F (𝓝[>] 0) := by
  have he := centerlaw18_paths hb hg
  exact ⟨he,centerlaw18_entropy hp hb (hg.congr' (he.mono fun _ h => h.symm))⟩

end Selection
