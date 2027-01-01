import Run18Rows

/-! Exact count in a fixed row, including a proof that the winning
root set is finite. -/
noncomputable section
open Real Set
open scoped Classical
namespace Selection

variable {n k l m : ℕ} [NeZero n] {a h : ℝ}

theorem run18_roots_finite (ha : 1 < a) (h : ℝ) (hn : k+l+m ≤ n) :
    (run18Roots n k l m a h).Finite := by
  let B := Orbit11Block.canon hn
  apply Set.Finite.of_finite_image (f := run18Ray a h B)
  · apply (upper17_finite ha h).subset
    rintro p ⟨u,hu,rfl⟩
    exact (run18_realize ha B hu).1
  intro u hu v hv he
  exact (run18_inj ha (B := B) (C := B) hu.1 hv.1 he).2

theorem run18_row_count (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (hn : k+l+m = n) (hm : 0 < m) :
    (run18Winners n k l m a h).ncard =
      n.choose k * (n-k).choose l * (run18Roots n k l m a h).ncard := by
  have he := Nat.card_congr (Equiv.ofBijective _
    (run18_bijection (k := k) (l := l) ha hh hm))
  rw [Nat.card_prod,run18_blocks_card hn,Nat.card_coe_set_eq,Nat.card_coe_set_eq] at he
  exact he.symm

theorem run18_binary (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (hk : k < n) :
    (run18Winners n k 0 (n-k) a h).ncard =
      if (1:ℝ)/2 ∈ run18Roots n k 0 (n-k) a h then n.choose k else 0 := by
  have hr : ∀ u ∈ run18Roots n k 0 (n-k) a h, u = (1:ℝ)/2 := by
    intro u hu
    exact hu.1.pair rfl
  rw [run18_row_count ha hh (by omega) (by omega),Nat.choose_zero_right,mul_one]
  split_ifs with hx
  · have he : run18Roots n k 0 (n-k) a h = {(1:ℝ)/2} := by
      ext u
      exact ⟨fun hu => hr u hu,fun hu => (mem_singleton_iff.mp hu).symm ▸ hx⟩
    rw [he,ncard_singleton,mul_one]
  have he : run18Roots n k 0 (n-k) a h = ∅ := eq_empty_iff_forall_not_mem.mpr
    (fun u hu => hx ((hr u hu) ▸ hu))
  rw [he,ncard_empty,mul_zero]

end Selection

