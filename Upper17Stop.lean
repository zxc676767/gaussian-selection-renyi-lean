import Upper17Gap

noncomputable section
open Real Set
namespace Selection

/-- A same-row separation test. Pairs of angles from different rows
never need to be compared. -/
def Upper17Apart (n : ℕ) (α h δ : ℝ) : Prop :=
  ∀ r ∈ fill15UpperRows n h, ∀ u ∈ upper17Wins n α h r,
    ∀ v ∈ upper17Wins n α h r, u ≠ v → δ ≤ dist u v

variable {n d : ℕ} [NeZero n] {α h δ : ℝ}

theorem upper17_at (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (hd : 0 < d) (hs : Upper17Apart n α h (2/d)) :
    upper16All n α h d = {p : Fin n → ℝ | Orbit11Opt true α h p} := by
  apply Set.Subset.antisymm (fun _ hp => upper16_exact ha hh hp)
  intro p hp
  obtain ⟨k,l,hr,H,u,hu,he,σ,rfl⟩ := (fill15_upper ha hh).mp hp
  obtain ⟨j,hj,hdist⟩ := upper16_complete ha hh hr hu he hd
  let v := upper16Pick n k l α h d j
  have hq : orbit11Point α h v H ∈ upper16Net n α h d :=
    Finset.mem_image.mpr ⟨((k,l),j),hj,upper16_center_eq H⟩
  refine ⟨_,hq,σ,?_⟩
  by_cases hl : l = 0
  · subst l
    rw [upper17_empty H α h u v]
  obtain ⟨_,hv,hw⟩ := upper16_sound ha hh hj
  have hev : v = u := by
    by_contra hne
    exact hdist.not_le (hs (k,l) hr v ⟨Nat.pos_of_ne_zero hl,hv,hw⟩
      u ⟨Nat.pos_of_ne_zero hl,hu,he⟩ hne)
  rw [hev]

theorem upper17_stop (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (he : 0 < δ) (hs : Upper17Apart n α h δ) (hd : ⌈2/δ⌉₊ ≤ d) :
    upper16All n α h d = {p : Fin n → ℝ | Orbit11Opt true α h p} := by
  have hr := (Nat.le_ceil (2/δ)).trans (Nat.cast_le.mpr hd)
  have hp : 0 < (d:ℝ) := lt_of_lt_of_le (by positivity) hr
  apply upper17_at ha hh (Nat.cast_pos.mp hp)
  intro r hrow u hu v hv hne
  refine le_trans ?_ (hs r hrow u hu v hv hne)
  rw [div_le_iff₀ hp,mul_comm]
  exact (div_le_iff₀ he).mp hr

theorem upper17_explicit (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (he : 0 < upper17Gap n α h) (hd : upper17Stop n α h ≤ d) :
    upper16All n α h d = {p : Fin n → ℝ | Orbit11Opt true α h p} :=
  upper17_stop ha hh he (fun ⟨_,_⟩ hr _ hu _ hv hn => upper17_gap_le hr hu hv hn) hd

theorem upper17_finite_iff (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    {p : Fin n → ℝ | Orbit11Opt true α h p}.Finite ↔ 0 < upper17Gap n α h := by
  refine ⟨fun hf => upper17_rows_positive (upper17_wins_finite ha hh hf),fun hs => ?_⟩
  rw [←upper17_explicit ha hh hs le_rfl]
  exact upper16_finite _ _ _ _

theorem upper17_rows_iff (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    {p : Fin n → ℝ | Orbit11Opt true α h p}.Finite ↔
      ∀ r ∈ fill15UpperRows n h, (upper17Wins n α h r).Finite :=
  ⟨upper17_wins_finite ha hh,fun hf =>
    (upper17_finite_iff ha hh).mpr (upper17_rows_positive hf)⟩

end Selection