import Run18SecantBend

/-! Sufficient curvature bound for the centered objective, allowing concave functions without any assumed derivatives. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {x y z t m D L δ ε : ℝ} {A B U V : ℝ → ℝ} {s : Set ℝ}
variable {ι : Type*} {F : Filter ι}

theorem sec18_second {T : ℝ → ℝ} (hx : x < z)
    (hu : ∀ t ∈ Icc x z, HasDerivAt U (T t) t)
    (ht : ∀ t ∈ Icc x z, -D ≤ T t) :
    U x - U z ≤ D*(z-x) := by
  obtain ⟨t,ht',he⟩ := sec18_mean hx hu
  have hh := (ht t (Ioo_subset_Icc_self ht')).trans_eq he.symm
  rw [sec18S,le_div_iff₀ (sub_pos.mpr hx)] at hh
  linarith only [hh]

theorem sec18_curve {T : ℝ → ℝ} (hx : x < y) (hy : y < z)
    (hs : x ∈ s) (ht : z ∈ s) (hA : ConcaveOn ℝ s A)
    (hv : V = fun t => A t - B t) (hD : 0 ≤ D)
    (hb : ∀ t ∈ s, HasDerivAt B (U t) t)
    (hu : ∀ t ∈ s, HasDerivAt U (T t) t)
    (hl : ∀ t ∈ s, -D ≤ T t) :
    sec18S V y z - sec18S V x y ≤ D*(z-x) := by
  have hi : Icc x z ⊆ s := hA.1.ordConnected.out hs ht
  apply sec18_center hx hy hs ht hA hv
  apply sec18_bend (U:=U) hx hy hD (fun t h => hb t (hi h))
  intro a ha b hb' hab
  have hj : Icc a b ⊆ s := hA.1.ordConnected.out (hi ha) (hi hb')
  exact sec18_second hab (fun t h => hu t (hj h)) (fun t h => hl t (hj h))

end Selection
