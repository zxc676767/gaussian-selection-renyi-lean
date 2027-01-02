import Run18SecantBase

/-! Only a one-sided Lipschitz bound on the derivative of the subtracted function is needed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {x y z t m D L δ ε : ℝ} {A B U V : ℝ → ℝ} {s : Set ℝ}
variable {ι : Type*} {F : Filter ι}

theorem sec18_bend (hx : x < y) (hy : y < z) (hD : 0 ≤ D)
    (hb : ∀ t ∈ Icc x z, HasDerivAt B (U t) t)
    (hl : ∀ a ∈ Icc x z, ∀ b ∈ Icc x z, a < b → U a - U b ≤ D*(b-a)) :
    sec18S B x y - sec18S B y z ≤ D*(z-x) := by
  obtain ⟨a,ha,he⟩ := sec18_mean (V:=B) (U:=U) hx
    (fun t ht => hb t ⟨ht.1,ht.2.trans hy.le⟩)
  obtain ⟨b,hb',hf⟩ := sec18_mean (V:=B) (U:=U) hy
    (fun t ht => hb t ⟨hx.le.trans ht.1,ht.2⟩)
  rw [he,hf]
  exact (hl a ⟨ha.1.le,(ha.2.trans hy).le⟩ b ⟨(hx.trans hb'.1).le,hb'.2.le⟩
    (ha.2.trans hb'.1)).trans (mul_le_mul_of_nonneg_left (sub_le_sub hb'.2.le ha.1.le) hD)

theorem sec18_center (hx : x < y) (hy : y < z)
    (hs : x ∈ s) (ht : z ∈ s) (hA : ConcaveOn ℝ s A)
    (hv : V = fun t => A t - B t)
    (hb : sec18S B x y - sec18S B y z ≤ D*(z-x)) :
    sec18S V y z - sec18S V x y ≤ D*(z-x) := by
  have ha : sec18S A y z ≤ sec18S A x y := hA.slope_anti_adjacent hs ht hx hy
  rw [hv,sec18_diff,sec18_diff]
  linarith only [ha,hb]

end Selection
