import Run18PeakPairLarge

/-! Count the split winners in their own row at any complete layer even if a second row also wins. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {d : ℕ}

theorem peaktie18_split (hc : 1 ≤ c) (hu : 0 < u) (hh : h ∈ Ioc 0 (log 2))
    (hs : peakpin18Split c u h) (hd : Upper17Complete (c+1+1) (1+u) h d) :
    let N := c+1+1
    let k := run18Weight N 1 1 (1+u) h d
    0 < k ∧ (tailsplit18Roots c (1+u) h).ncard = k ∧
      (run18Winners N 1 1 c (1+u) h).ncard = N*(c+1)*k := by
  have ha := lt_add_of_pos_right (1:ℝ) hu
  have hn := ordmax18_domain hc hh
  obtain ⟨p,hp,ht⟩ := hs
  have hr : (1,1) ∈ fill15UpperRows (c+1+1) h := by
    have H : p ∈ {q : Fin (c+1+1) → ℝ | Orbit11Opt true (1+u) h q} := hp
    rw [run18_union ha hn] at H
    obtain ⟨⟨r,s⟩,hy,hq⟩ := mem_iUnion₂.mp H
    have hx : Orbit11Pattern p 1 1 c := Or.inr ht
    have he := hx.unique hq.2
    change 1 = r ∧ 1 = s ∧ _ at he
    rwa [←he.1,←he.2.1] at hy
  have he : run18Winners (c+1+1) 1 1 c (1+u) h =
      run18Slice (c+1+1) (1+u) h d (1,1) := by
    ext q
    exact ⟨fun hq => ⟨hq,(hd _).mpr hq.1⟩,fun hq => hq.1⟩
  have hw := congrArg Set.ncard he
  rw [run18_slice_count ha hn hr,←run18_weight ha hn hr,Nat.choose_one_right,
    Nat.add_sub_cancel,Nat.choose_one_right] at hw
  have ht' := hw
  rw [run18_row_count ha hn (by omega) hc,Nat.choose_one_right,
    Nat.add_sub_cancel,Nat.choose_one_right] at ht'
  have hk : (tailsplit18Roots c (1+u) h).ncard = run18Weight (c+1+1) 1 1 (1+u) h d :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (c+1+1)*(c+1)) ht'
  refine ⟨?_,hk,hw⟩
  have hv : p ∈ run18Winners (c+1+1) 1 1 c (1+u) h := ⟨hp,Or.inr ht⟩
  obtain ⟨_,w,hw',_⟩ := run18_extract ha hn hc hv
  exact ((Set.ncard_pos (run18_roots_finite ha h (by omega : 1+1+c ≤ c+1+1))).mpr
    ⟨w,hw'⟩).trans_eq hk

end Selection
