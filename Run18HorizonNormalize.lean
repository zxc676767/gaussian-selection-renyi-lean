import Run18HorizonInput

/-! A factor converging to one does not alter a scaled log limit. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {ι : Type*} {F : Filter ι} {b f g : ι → ℝ} {z : ℝ} {n : ℕ}

theorem horizon18_normalize {u : ℝ} (hu : 0 < u)
    (hb : Tendsto b F (𝓝[>] 0)) (hf : ∀ᶠ i in F, 0 < f i)
    (ht : Tendsto (fun i => b i*log (1/f i)) F (𝓝 z))
    (hg : Tendsto (fun i => g i/f i) F (𝓝 1)) :
    Tendsto (fun i => b i*log (u/g i)) F (𝓝 z) := by
  have h0 := tendsto_nhdsWithin_iff.mp hb |>.1
  have hl := ht.add (h0.mul (tendsto_const_nhds (x := log u) |>.sub (hg.log one_ne_zero)))
  rw [zero_mul,add_zero] at hl
  apply hl.congr'
  filter_upwards [hf,hg.eventually (lt_mem_nhds zero_lt_one)] with i hi he
  have hp := (div_pos_iff_of_pos_right hi).mp (show 0 < g i/f i from he)
  rw [one_div,log_inv,log_div hp.ne' hi.ne',log_div hu.ne' hp.ne']
  ring

theorem horizon18_product (hb : Tendsto b F (𝓝[>] 0)) (hf : ∀ᶠ i in F, 0 < f i)
    (ht : Tendsto (fun i => b i*log (1/f i)) F (𝓝 z)) :
    Tendsto (fun i => b i*log (1/(b i*f i))) F (𝓝 z) := by
  have hl := (horizon18_log hb).add ht
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards [hf,tendsto_nhdsWithin_iff.mp hb |>.2] with i hi he
  have hp : 0 < b i := he
  simp only [one_div,log_inv,log_mul hp.ne' hi.ne']
  ring

end Selection
