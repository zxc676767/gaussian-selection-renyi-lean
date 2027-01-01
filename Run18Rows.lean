import Run18Roots

/-! A bijective description of each full-support row at a fixed input.
No uniqueness of a winning root is required. -/
noncomputable section
open Real Set
namespace Selection

variable {n k l m : ℕ} [NeZero n] {p : Fin n → ℝ} {a h u : ℝ}

def run18Winners (n k l m : ℕ) [NeZero n] (a h : ℝ) : Set (Fin n → ℝ) :=
  {p | Orbit11Opt true a h p ∧ Orbit11Pattern p k l m}

theorem run18_ray_data (ha : 1 < a) (B : Orbit11Block n k l m)
    (R : Orbit11Root k l m a h u) :
    Law (run18Ray a h B u) ∧ entropy a (run18Ray a h B u) = h ∧
    gaussianWidth (run18Ray a h B u) = orbit11Width k l m a h u := by
  obtain ⟨σ,hσ⟩ := B.ray_orbit R.shape (R.scale ha).1
  have he : run18Ray a h B u = orbit11Law a h u B.bound ∘ σ := hσ
  rw [he]
  obtain ⟨hp,hq⟩ := R.feasible ha B.bound
  exact ⟨law_comp_perm hp σ,(entropy_permute _ _ σ).trans hq,
    (gaussianWidth_perm _ σ).trans (R.value ha B.bound)⟩

theorem run18_realize (ha : 1 < a) (B : Orbit11Block n k l m)
    (hu : u ∈ run18Roots n k l m a h) :
    run18Ray a h B u ∈ run18Winners n k l m a h := by
  obtain ⟨hp,he,hw⟩ := run18_ray_data ha B hu.1
  obtain ⟨x,y,z,L,_⟩ := run18_identify ha B hu.1
  exact ⟨⟨hp,he,(orbit11_max_test ha hp he).mpr (hw.trans hu.2)⟩,
    Or.inr ⟨x,y,z,L⟩⟩

theorem run18_extract (ha : 1 < a) (hh : h ∈ Ioo 0 (log n)) (hm : 0 < m)
    (hp : p ∈ run18Winners n k l m a h) :
    ∃ B : Orbit11Block n k l m, ∃ u ∈ run18Roots n k l m a h, run18Ray a h B u = p := by
  obtain ⟨ho,K⟩ := hp
  obtain ⟨_,hs,_⟩ := max_solution ha hh.1 hh.2 ho.1 ho.2.1 ho.2.2
  rcases K with ⟨_,_,he,_⟩|⟨x,y,z,L⟩
  · exact (hm.ne' he).elim
  obtain ⟨R,hr⟩ := L.priced ha hs
  have he : run18Ray a h L.block (orbit11Fraction l a x y z) = p := hr.symm
  have hw := (run18_ray_data ha L.block R).2.2
  rw [he] at hw
  exact ⟨L.block,_,⟨R,hw.symm.trans ((orbit11_max_test ha ho.1 ho.2.1).mp ho.2.2)⟩,he⟩

theorem run18_bijection (ha : 1 < a) (hh : h ∈ Ioo 0 (log n)) (hm : 0 < m) :
    Function.Bijective (fun q : Orbit11Block n k l m × ↥(run18Roots n k l m a h) =>
      (⟨run18Ray a h q.1 q.2.val, run18_realize ha q.1 q.2.property⟩ :
        ↥(run18Winners n k l m a h))) := by
  constructor
  · intro x y he
    have h := run18_inj ha (B := x.1) (C := y.1) x.2.property.1 y.2.property.1
      (congrArg Subtype.val he)
    exact Prod.ext h.1 (Subtype.ext h.2)
  intro q
  obtain ⟨B,u,hu,hq⟩ := run18_extract ha hh hm q.property
  exact ⟨⟨B,u,hu⟩,Subtype.ext hq⟩

end Selection

