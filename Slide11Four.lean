import Slide11Margin

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open SharpGap
variable {n : ℕ} {p v : Fin n → ℝ} {i j k l : Fin n} {z β : ℝ}

theorem slide11_ratio_four (hs : Slide11Span (-30000000) 30000000) (hp : Law p) (hb : 0.23 ≤ β)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k) (hl : 0 < p l)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hz : 6*z ≤ 2*v i+2*v j+v k+v l) (hab : 2*z ≤ v i+v j) :
    let Y := fun x => gaussianJ p v x ^ β
    StrictMonoOn (fun t => deriv Y (z+t) / (1-0.091*t^2/2)) (Icc (-3:ℝ) 3) ∧
    ∀ a b c : ℝ, z-3 ≤ c → a ≤ z+3 → c ≤ b → b ≤ a → c < a → (a+b+c)/3 ≤ z →
      0 < divided Y a b - divided Y b c := by
  have he := tilt_log_envelope hi hj hk hl hij hik hil hjk hjl hkl hz hab
  have hm := zone_ratio (gaussianJ_pos hp v) (gaussianJ_differentiable hp v)
    (gaussianJ_twice hp v) hb (z := z) (fun _ hy => slide11_margin hp he hs hy)
  exact ⟨hm,fun _ _ _ hc ha hcb hba hca hv =>
    tilt_weight_gaussian (p := p) (v := v) (β := β) (κ := 0.091) (z := z) hp
      (by linarith) (by norm_num) (by norm_num) hm hc ha hcb hba hca hv⟩

end Selection
