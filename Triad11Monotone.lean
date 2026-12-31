import Triad11Pressure

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open SharpGap
variable {ε : ℝ} {n : ℕ} {u c : Fin n → ℝ} {α t m a b : ℝ}

theorem triad11_power (hp : Law u) (c : Fin n → ℝ) (α m t : ℝ) :
    let Y := fun s => gaussianJ u c (m+s) ^ (α-1)
    HasDerivAt (deriv Y) (deriv Y t * sharp9H u c (α-1) (-(m+t))) t := by
  intro Y
  let J := gaussianJ u c
  have h1 := gaussianJ_pos hp c
  have h2 := gaussianJ_differentiable hp c
  have h3 := gaussianJ_twice hp c
  have hY : Differentiable ℝ (fun s => J s ^ (α-1)) := fun s =>
    ((h2 s).hasDerivAt.rpow_const (Or.inl (h1 s).ne')).differentiableAt
  have he : deriv Y = fun s => deriv (fun z => J z ^ (α-1)) (m+s) :=
    funext fun s => (tilt_translate hY m s).deriv
  rw [he]
  have h4 := short_power_second h1 h2 (h3 (m+t)).hasDerivAt (α-1)
  convert h4.comp t ((hasDerivAt_id' t).const_add m) using 1
  dsimp only [J,sharp9H]
  rw [((h2 (m+t)).hasDerivAt.rpow_const (p := α-1) (Or.inl (h1 (m+t)).ne')).deriv,
    show (gaussianJ u c (m+t))^(α-1-1) =
      (gaussianJ u c (m+t))^(α-1-1-1) * gaussianJ u c (m+t) by
        rw [← Real.rpow_add_one (h1 _).ne', sub_add_cancel],
    nearSecond_eq hp]
  unfold gaussianM nearSecond
  rw [neg_neg]
  have hJ := h1 (m+t)
  have hD := gaussianJ_deriv_pos hp c (m+t)
  field_simp
  ring

theorem triad11_power_pos (hp : Law u) (c : Fin n → ℝ) (hα : 1 < α) (m t : ℝ) :
    0 < deriv (fun s => gaussianJ u c (m+s) ^ (α-1)) t := by
  rw [((tilt_translate (gaussianJ_differentiable hp c) m t).rpow_const
    (p := α-1) (Or.inl (gaussianJ_pos hp c _).ne')).deriv]
  have h1 := sub_pos.mpr hα
  have h2 := gaussianJ_pos hp c (m+t)
  have h3 := gaussianJ_deriv_pos hp c (m+t)
  positivity

theorem triad11_monotone (hp : Law u) (hα : 1 < α)
    (hw : ∀ t ∈ Icc b a, 0 < triad11Weight ε t)
    (hm : ∀ t ∈ Ioo b a,
      triad11WeightD ε t / triad11Weight ε t < sharp9H u c (α-1) (-(m+t))) :
    let Y := fun s => gaussianJ u c (m+s) ^ (α-1)
    StrictMonoOn (fun t => deriv Y t / triad11Weight ε t) (Icc b a) := by
  intro Y
  have hF (t) (ht : t ∈ Icc b a) :=
    (triad11_power hp c α m t).div (triad11_weightD ε t) (hw t ht).ne'
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
  intro t ht
  rw [interior_Icc] at ht
  have h := Ioo_subset_Icc_self ht
  rw [(hF t h).deriv]
  apply div_pos _ (pow_pos (hw t h) 2)
  have hpos := triad11_power_pos hp c hα m t
  have hd := (div_lt_iff₀ (hw t h)).mp (hm t ht)
  linarith only [mul_lt_mul_of_pos_left hd hpos]

end Selection
