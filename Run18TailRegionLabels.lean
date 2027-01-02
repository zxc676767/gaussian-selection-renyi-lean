import Run18TailRegionModel

/-! The two mass classes recover the complete placement, including the case of full support. -/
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

theorem tailreg18_injective (hy : 0 < y) (hx : y < x) :
    Function.Injective (tailreg18Law (n:=n) (d:=d) (l:=l) x y) := by
  rintro ⟨s,t⟩ ⟨u,w⟩ he
  have h1 := congrArg (fun p => massClass p x) he
  have h2 := congrArg (fun p => massClass p y) he
  dsimp only at h1 h2
  rw [tailreg18_first hy hx,tailreg18_first hy hx] at h1
  rw [tailreg18_second hy hx,tailreg18_second hy hx] at h2
  have hsu : s = u := Subtype.ext h1
  subst u
  have htw : t = w := Subtype.ext h2
  rw [htw]

theorem tailreg18_range {p : Fin n → ℝ} (ht : TwoMass p d l x y) :
    p ∈ range (tailreg18Law (n:=n) (d:=d) (l:=l) x y) := by
  have hs : massClass p y ⊆ (massClass p x)ᶜ :=
    fun _ hi => Finset.mem_compl.mpr fun he => Finset.disjoint_left.mp ht.disjoint he hi
  let s : Run18Labels n d l := ⟨⟨massClass p x,ht.2.2.1⟩,massClass p y,
    Finset.mem_powersetCard.mpr ⟨hs,ht.2.2.2.1⟩⟩
  refine ⟨s,?_⟩
  funext i
  simp only [tailreg18Law,s,mem_massClass]
  split_ifs with hx hy
  · exact hx.symm
  · exact hy.symm
  exact (((ht.2.2.2.2 i).resolve_left hx).resolve_left hy).symm

end Selection
