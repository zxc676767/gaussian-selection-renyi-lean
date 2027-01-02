import Run18RateTransferDown

/-! If the minimum value is unchanged under a dimension increase, all minimizing support sizes persist. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {d k : ℕ}

theorem ratetransfer18_up (hu : 0 < u) (hd : d ≤ n)
    (he : orbit11Answer false (d+1) (1+u) h = orbit11Answer false (n+1) (1+u) h)
    (hw : k ∈ trsupp18Sizes d u h) : k ∈ trsupp18Sizes n u h := by
  have ha := lt_add_of_pos_right (1:ℝ) hu
  have hs : k ∈ Orbit11Supports false (d+1) (1+u) h := (orbit11_supports_iff ha).mpr hw
  obtain ⟨i,j,l,S,rfl,ht⟩ := hs
  obtain ⟨z,hz,hv⟩ := (S.has_winner ha le_rfl le_rfl).mp ht
  have hk := S.1.trans (Nat.succ_le_succ hd)
  apply (orbit11_supports_iff (n:=n+1) (upper:=false) (h:=h) ha).mp
  exact ⟨i,j,l,S.change hk,rfl,((S.change hk).has_winner ha le_rfl le_rfl).mpr
    ⟨z,hz,hv.trans he⟩⟩

theorem ratetransfer18_eq (hu : 0 < u) (hd : d ≤ n)
    (he : orbit11Answer false (d+1) (1+u) h = orbit11Answer false (n+1) (1+u) h) :
    trsupp18Sizes d u h = trsupp18Sizes n u h ∩ Iic (d+1) := by
  ext k
  constructor
  · intro hw
    refine ⟨ratetransfer18_up hu hd he hw,?_⟩
    obtain ⟨p,_,rfl⟩ := hw
    simpa only [mem_Iic,Fintype.card_fin] using Finset.card_le_univ (positiveSupport p)
  exact fun hq => (ratetransfer18_down hu hd hq.2 hq.1).1

end Selection
