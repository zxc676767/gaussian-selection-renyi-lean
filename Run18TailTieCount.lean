import Run18TailTieAll

/-! Counting one winning orbit does not require it to be the only one. -/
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

theorem tailtie18_size (hl : 0 < l) (ha : 1 < a) (hw : tailbr18Win n l a h) :
    (tailtie18Orbit n l a h).Finite ∧
      (tailtie18Orbit n l a h).ncard = (n+1)*n.choose l := by
  obtain ⟨p,hp,x,y,ht⟩ := hw
  have he : tailtie18Orbit n l a h =
      range (tailreg18Law (n:=n+1) (d:=1) (l:=l) x y) := by
    ext q
    constructor
    · rintro ⟨hq,hf,hs⟩
      obtain ⟨σ,rfl⟩ := tailflat18_orbit ha hl hq hf hs hp.1 hp.2.1 ⟨x,y,ht⟩
      exact tailreg18_range (ht.perm σ)
    rintro ⟨s,rfl⟩
    obtain ⟨σ,hσ⟩ := ht.permutation (tailreg18_model ht.1 ht.2.1 s)
    rw [hσ]
    exact ⟨law_comp_perm hp.1 σ,(entropy_permute _ _ _).trans hp.2.1,x,y,ht.perm σ⟩
  rw [he]
  refine ⟨finite_range _,?_⟩
  rw [← image_univ,ncard_image_of_injective _ (tailreg18_injective ht.1 ht.2.1),
    ncard_univ,Nat.card_eq_fintype_card,run18_labels_card,Nat.choose_one_right,
    Nat.add_sub_cancel]

theorem tailtie18_count (hd : 0 < d) (ha : 1 < a) (ht : tailbr18Tie n d (d+1) a h) :
    {p : Fin (n+1) → ℝ | Orbit11Opt false a h p}.ncard =
      (n+1)*(n+1).choose (d+1) := by
  obtain ⟨hf,h1⟩ := tailtie18_size hd ha ht.2.1
  obtain ⟨hg,h2⟩ := tailtie18_size (Nat.succ_pos _) ha ht.2.2
  rw [tailtie18_union hd (Nat.succ_pos _) ha ht,
    ncard_union_eq (tailtie18_disjoint n (by omega) a h) hf hg,
    h1,h2,← Nat.left_distrib,Nat.choose_succ_succ]

end Selection
