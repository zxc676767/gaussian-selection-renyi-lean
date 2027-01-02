import Run18RateDilScale

/-! Expansion under a change of scale with the prescribed first derivative. Continuity is enough at a vanishing coordinate. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratedil18_scalar (hb : Tendsto b F (𝓝[>] 0)) (hd : Tendsto g F (𝓝 1))
    (he : Tendsto (fun i => (g i-1) / ratescale18R (b i)) F (𝓝 ratedil18K))
    (hf : Tendsto f F (𝓝 x)) :
    Tendsto (fun i => (tailtay18C * ratedil18D (b i) * shiftpair18F (f i/g i) -
      tailtay18C * shiftpair18F (f i)) / ratescale18R (b i)) F
      (𝓝 (ratequant18A * ratecost18P x)) := by
  have hl := ratedil18_log hd he
  have ho := (ratedil18_fix hb he).mul ((shiftpair18_continuous.tendsto _).comp
    (hf.div hd one_ne_zero))
  have hp := (hl.const_mul 2).mul ((ratecost18_cont.tendsto x).comp hf)
  have hq := ((hd.log one_ne_zero).mul hl).mul hf
  have ht := ((ho.add hp).add hq).const_mul tailtay18C
  simp only [zero_mul,zero_add,log_one,add_zero] at ht
  have ha : tailtay18C * (2 * ratedil18K * ratecost18P x) =
      ratequant18A * ratecost18P x := by
    rw [ratedil18K]
    have h := tailunif18_pos
    field_simp
    ring
  rw [ha] at ht
  apply ht.congr'
  filter_upwards [hd.eventually (lt_mem_nhds zero_lt_one)] with i hi
  simp only [Function.comp_apply,Pi.div_apply]
  have hc := ratedil18_identity hi (f i)
  linear_combination -tailtay18C / ratescale18R (b i) * hc

end Selection
