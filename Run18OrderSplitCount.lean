import Run18OrderSplitLevel
import Run18TailSplitLayer
import Run18OrderMaxOptions

/-! Count the winning split parameters at every complete layer, including the entropy log two. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c d : ℕ}

theorem ordsplit18_count (hc : 1 ≤ c) (hu : 0 < u) (hh : h ∈ Ioc 0 (log 2))
    (hs : ordsplit18All c u h) (hd : Upper17Complete (c+1+1) (1+u) h d) :
    let N := c+1+1
    let k := run18Weight N 1 1 (1+u) h d
    0 < k ∧ (tailsplit18Roots c (1+u) h).ncard = k ∧
      {p : Fin (c+1+1) → ℝ | Orbit11Opt true (1+u) h p}.ncard = N*(c+1)*k := by
  have ha := lt_add_of_pos_right (1:ℝ) hu
  have hn := ordmax18_domain hc hh
  have hw := run18_single_row ha hn (tailsplit18_row hs) hd
  rw [Nat.choose_one_right,Nat.add_sub_cancel,Nat.choose_one_right] at hw
  have he : {p : Fin (c+1+1) → ℝ | Orbit11Opt true (1+u) h p} =
      run18Winners (c+1+1) 1 1 c (1+u) h := by
    ext p
    exact ⟨fun hp => ⟨hp,Or.inr (hs p hp)⟩,fun hp => hp.1⟩
  have ht := hw
  rw [he,run18_row_count ha hn (by omega) hc,Nat.choose_one_right,Nat.add_sub_cancel,
    Nat.choose_one_right] at ht
  have hr : (tailsplit18Roots c (1+u) h).ncard = run18Weight (c+1+1) 1 1 (1+u) h d :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (c+1+1)*(c+1)) ht
  refine ⟨?_,hr,hw⟩
  obtain ⟨p,hp⟩ := orbit12_achieved (n:=c+1+1) true ha (Ioo_subset_Icc_self hn)
  have hv : p ∈ run18Winners (c+1+1) 1 1 c (1+u) h := ⟨hp,Or.inr (hs p hp)⟩
  obtain ⟨_,w,hw',_⟩ := run18_extract ha hn hc hv
  exact ((Set.ncard_pos (run18_roots_finite ha h (by omega : 1+1+c ≤ c+1+1))).mpr
    ⟨w,hw'⟩).trans_eq hr

end Selection
