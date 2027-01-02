import Run18TailSplitShape
import Orbit11Ranks
import Fill15Upper
import Orbit11Pattern

/-! At every order above one and positive entropy through log two, only the two possible multiplicity rows remain, including at the upper entropy endpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ} {q : Fin (c+1+1) → ℝ}

theorem ordmax18_domain (hc : 1 ≤ c) (hh : h ∈ Ioc 0 (log 2)) :
    h ∈ Ioo 0 (log ↑(c+1+1 : ℕ)) := by
  have hi : (2:ℝ) < ↑(c+1+1 : ℕ) := by exact_mod_cast (show 2 < c+1+1 by omega)
  exact ⟨hh.1,hh.2.trans_lt (log_lt_log (by norm_num) hi)⟩

theorem ordmax18_options (hc : 1 ≤ c) (ha : 1 < a) (hh : h ∈ Ioc 0 (log 2))
    (ho : Orbit11Opt true a h q) : TwoPattern q 1 (c+1) ∨ tailsplit18Shape q := by
  have hn := ordmax18_domain hc hh
  obtain ⟨k,d,hd,hk,v,hv,_,σ,he⟩ := (fill15_upper_cover ha hn).mp ho
  have ht := (fill15_slots hn.2).mpr ⟨hd,rfl⟩
  have hs : Orbit11Pattern q k d (c+1+1-(k+d)) := by
    rw [he]
    exact (ht.1.pattern ha hv).perm σ
  have hu : ⌈exp h⌉₊ ≤ 2 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_ofNat]
    exact (Real.le_log_iff_exp_le (by norm_num)).mp hh.2
  simp only [fill15UpperRows,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico,
    Finset.mem_range] at hd
  have h1 : k = 1 := by omega
  subst k
  rcases hs with ⟨_,_,hm,_⟩ | ⟨x,y,z,L⟩
  · omega
  rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl
  · left
    have H := L.two rfl
    rw [show c+1+1-(1+0) = c+1 by omega] at H
    exact ⟨x,z,H⟩
  right
  rw [show c+1+1-(1+1) = c by omega] at L
  exact ⟨x,y,z,L⟩

theorem ordmax18_not (ht : tailsplit18Shape q) : ¬ TwoPattern q 1 (c+1) := by
  obtain ⟨x,y,z,L⟩ := ht
  rintro ⟨b,d,H⟩
  have hs := H.small
  rw [L.three Nat.one_pos] at hs
  omega

end Selection
