import Run18LabelBlockTriple

/-! The finite selection of triples represents exactly the disjoint blocks of the requested sizes. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Finset
variable {x y z : ℝ} {upper : Bool}

def labelblock18Code (B : Orbit11Block n k l m) : LabelBlock18Triple n :=
  ⟨B.first,B.second,B.third⟩

theorem labelblock18_code (B : Orbit11Block n k l m) :
    labelblock18Code B ∈ labelblock18Set n k l m := by
  rw [labelblock18Code,labelblock18Set,mem_sigma,mem_sigma]
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _,B.cardA⟩,
    mem_powersetCard.mpr ⟨?_,B.cardB⟩,mem_powersetCard.mpr ⟨?_,B.cardC⟩⟩
  · exact fun i hi => mem_sdiff.mpr ⟨mem_univ i,disjoint_left.mp B.ab.symm hi⟩
  exact fun i hi => mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ i,
    disjoint_left.mp B.ac.symm hi⟩,disjoint_left.mp B.bc.symm hi⟩

theorem labelblock18_decode {t : LabelBlock18Triple n} (ht : t ∈ labelblock18Set n k l m) :
    ∃ B : Orbit11Block n k l m, labelblock18Code B = t := by
  rcases t with ⟨A,B,C⟩
  simp only [labelblock18Set,mem_sigma,mem_powersetCard] at ht
  obtain ⟨⟨_,ha⟩,⟨hb,hl⟩,hc,hm⟩ := ht
  have hab : Disjoint A B :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hb hj)).2 hi
  have hac : Disjoint A C :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (mem_sdiff.mp (hc hj)).1).2 hi
  have hbc : Disjoint B C :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hc hj)).2 hi
  exact ⟨⟨A,B,C,hab,hac,hbc,ha,hl,hm⟩,rfl⟩

end Selection
