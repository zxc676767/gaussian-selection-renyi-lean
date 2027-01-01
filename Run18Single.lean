import Run18Refine
import Tail18Final

/-! A single multiplicity row and a single occupied-bin count in all
the explicit interior bands below the last one. -/
noncomputable section
open Real Set
namespace Selection

variable {n k l j d : ℕ} [NeZero n] {a h : ℝ}

theorem run18_single_row (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (hr : ∀ p : Fin n → ℝ, Orbit11Opt true a h p → Orbit11Pattern p k l (n-(k+l)))
    (hc : Upper17Complete n a h d) :
    {p : Fin n → ℝ | Orbit11Opt true a h p}.ncard =
      n.choose k * (n-k).choose l * run18Weight n k l a h d := by
  have hs : (k,l) ∈ fill15UpperRows n h := by
    obtain ⟨p,hp⟩ := orbit12_achieved (n := n) true ha (Ioo_subset_Icc_self hh)
    have H : p ∈ {p : Fin n → ℝ | Orbit11Opt true a h p} := hp
    rw [run18_union ha hh] at H
    obtain ⟨⟨r,s⟩,ht,hq⟩ := mem_iUnion₂.mp H
    have he := (hr p hp).unique hq.2
    change k = r ∧ l = s ∧ _ at he
    rwa [he.1,he.2.1]
  have he : {p : Fin n → ℝ | Orbit11Opt true a h p} =
      run18Slice n a h d (k,l) := by
    ext q
    constructor
    · intro hq
      exact ⟨⟨hq,hr q hq⟩,(hc _).mpr hq⟩
    exact fun hq => hq.1.1
  rw [he,run18_slice_count ha hh hs,run18_weight ha hh hs]

theorem run18_only_binary (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (hr : ∀ p : Fin n → ℝ, Orbit11Opt true a h p → (positiveMasses p).card ≤ 2) :
    run18First n a h = 1 ∧ run18Stable n a h = 1 := by
  apply run18_one ha hh
  apply (run18_one_iff ha hh).mpr
  intro k l ht u hu v hv
  by_cases hl : l = 0
  · exact (hu.1.pair hl).trans (hv.1.pair hl).symm
  have H := ((fill15_slots hh.2).mpr ⟨ht,rfl⟩).1.1
  have hp := run18_realize ha (Orbit11Block.canon H) hu
  have hx := hr _ hp.1
  rw [hp.2.three (Nat.pos_of_ne_zero hl)] at hx
  omega

theorem run18_band_count (hj : 0 < j) (hn : j+1 < n) (ha : 1 < a)
    (hs : (a-1)*(1+log n) ≤ 1/400)
    (hh : log j + tail18Gap n (a-1) ≤ h) (hu : h ≤ log ((j:ℝ)+1)) :
    let d := run18First n a h
    {p : Fin n → ℝ | Orbit11Opt true a h p}.ncard =
      n.choose j * (n-j) * (run18Bins n j 1 a h d).card := by
  have hjn : j < n := by omega
  have ht := hu.trans_lt (log_lt_log (by positivity) (by exact_mod_cast hn : (j:ℝ)+1 < n))
  have hg : 0 < tail18Gap n (a-1) := by
    have hb := sub_pos.mpr ha
    have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (hj.trans hjn)
    unfold tail18Gap tail18Radius
    positivity
  have h0 : 0 < h :=
    (add_pos_of_nonneg_of_pos (log_nonneg (by exact_mod_cast hj)) hg).trans_le hh
  have hh' : h ∈ Ioo 0 (log n) := ⟨h0,ht⟩
  have hc := (run18_least ha hh').1.1.2
  have hr : ∀ p : Fin n → ℝ, Orbit11Opt true a h p → Orbit11Pattern p j 1 (n-(j+1)) := by
    intro p hp
    obtain ⟨x,y,z,L,_⟩ := (tail18_bands hj hjn ha hs hh hu ht).1 hn p hp
    rw [← Nat.sub_sub]
    exact Or.inr ⟨x,y,z,L⟩
  simpa [run18Weight] using run18_single_row ha hh' hr hc

theorem run18_last {D : ℝ} (H : Tail18Last n a h D) :
    run18First n a h = 1 ∧ run18Stable n a h = 1 := by
  have hn := H.dim
  have hr := tail18_range (by omega : 0 < n-1) (by decide : 0 < (1:ℕ))
    H.order (exp_pos (-D))
    (by rw [← Nat.cast_add,show n-1+1=n by omega];exact H.small)
  have hj : (1:ℝ) ≤ ↑(n-1:ℕ) := by exact_mod_cast (show 1 ≤ n-1 by omega)
  have hp := ((log_nonneg hj).trans_lt hr.1).trans_le H.level
  refine run18_only_binary H.order ⟨hp,H.upper⟩ ?_
  intro p ho
  exact ((H.window ho.1 ho.2.1).max_shape ho.1 ho.2.1 ho.2.2).1

end Selection

