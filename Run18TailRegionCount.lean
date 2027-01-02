import Run18TailRegionLabels
import Run18TailFlatOrbit

/-! Every assignment of the leader and the positive followers occurs once. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

variable {a : ℝ} {d l : ℕ} {q : Fin (n+1) → ℝ} {S : Finset (Fin n)}

theorem tailreg18_set (hc : tailflat18Class n a h l) :
    ∃ x y : ℝ, 0 < y ∧ y < x ∧
      {p : Fin (n+1) → ℝ | Orbit11Opt false a h p} =
        range (tailreg18Law (n:=n+1) (d:=1) (l:=l) x y) := by
  obtain ⟨p,hp,he⟩ := hc.2
  obtain ⟨x,y,ht⟩ := ((hc.1 p).mp hp).2.2
  refine ⟨x,y,ht.1,ht.2.1,?_⟩
  ext q
  change Orbit11Opt false a h q ↔ _
  rw [he]
  constructor
  · rintro ⟨σ,rfl⟩
    exact tailreg18_range (ht.perm σ)
  rintro ⟨s,rfl⟩
  exact ht.permutation (tailreg18_model ht.1 ht.2.1 s)

theorem tailreg18_count (hc : tailflat18Class n a h l) :
    {p : Fin (n+1) → ℝ | Orbit11Opt false a h p}.ncard = (n+1)*n.choose l := by
  obtain ⟨x,y,hy,hx,he⟩ := tailreg18_set hc
  rw [he,← image_univ,ncard_image_of_injective _ (tailreg18_injective hy hx),
    ncard_univ,Nat.card_eq_fintype_card,run18_labels_card,Nat.choose_one_right,
    Nat.add_sub_cancel]

end Selection
