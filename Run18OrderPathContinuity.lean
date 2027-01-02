import Run18OrderPathBase

/-! Only positivity on the interval is needed for continuity, including laws with zeros. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l : ℕ} {p q : Fin n → ℝ} {a b c d x y u v s t h z w : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem ordpath18_cont (p : Fin n → ℝ) (hu : 0 < u) (hd : 0 < centerlaw18D u) :
    ContinuousAt (ordpath18M p) u := by
  have hs : ContinuousAt (fun v : ℝ => ∑ j, (p j)^(1+v)) u :=
    ContinuousOn.continuousAt (s := Ioi 0)
      (continuousOn_finset_sum _ fun j _ => continuousOn_const.rpow
        (continuousOn_const.add continuousOn_id) fun v hv =>
          Or.inr (by change 0 < v at hv; positivity)) (Ioi_mem_nhds hu)
  exact (continuousAt_const.sub hs).div ((ordpath18_den hu).mul (ordpath18_radius hu))
    (mul_pos hd (centerlaw18_radius u)).ne'

theorem ordpath18_interval (p : Fin n → ℝ) (hx : 0 < x) (hy : y ≤ u)
    (hd : ∀ v ∈ Ioc 0 u, 0 < centerlaw18D v) :
    ContinuousOn (ordpath18M p) (Icc x y) := by
  intro z hz
  exact (ordpath18_cont p (hx.trans_le hz.1)
    (hd z ⟨hx.trans_le hz.1,hz.2.trans hy⟩)).continuousWithinAt

end Selection
