import Run18LabelBlockClass
import Run18LabelBlockDecode

/-! The permutation orbit of a block law is the image of all triples, with no collisions for strictly ordered levels. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Finset
variable {x y z : ℝ} {upper : Bool}

def labelblock18Vector (x y z : ℝ) (t : LabelBlock18Triple n) (i : Fin n) : ℝ :=
  if i ∈ t.1 then x else if i ∈ t.2.1 then y else if i ∈ t.2.2 then z else 0

open Classical in
def labelblock18Orbit (p : Fin n → ℝ) :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).image fun σ : Equiv.Perm (Fin n) => p ∘ σ

theorem labelblock18_inj (hz : 0 < z) (hy : z < y) (hx : y < x) (n k l m : ℕ) :
    Set.InjOn (labelblock18Vector (n := n) x y z) (↑(labelblock18Set n k l m)) := by
  intro a ha b hb he
  obtain ⟨A,rfl⟩ := labelblock18_decode ha
  obtain ⟨B,rfl⟩ := labelblock18_decode hb
  change A.vector x y z = B.vector x y z at he
  obtain ⟨ha,hb,hc⟩ := labelblock18_class A hz hy hx
  rw [he] at ha hb hc
  obtain ⟨hd,he,hf⟩ := labelblock18_class B hz hy hx
  rw [labelblock18Code,labelblock18Code,← ha,← hb,← hc,hd,he,hf]

theorem labelblock18_image (B : Orbit11Block n k l m) (hz : 0 < z)
    (hy : z < y) (hx : y < x) :
    labelblock18Orbit (B.vector x y z) =
      (labelblock18Set n k l m).image (labelblock18Vector x y z) := by
  classical
  ext p
  rw [labelblock18Orbit,Finset.mem_image,Finset.mem_image]
  constructor
  · rintro ⟨σ,_,rfl⟩
    exact ⟨_,labelblock18_code (labelblock18Move B σ),labelblock18_move B σ x y z⟩
  rintro ⟨t,ht,rfl⟩
  obtain ⟨A,rfl⟩ := labelblock18_decode ht
  obtain ⟨σ,hσ⟩ := A.perm B hz hy hx
  exact ⟨σ,Finset.mem_univ _,hσ.symm⟩

end Selection
