import Anchor11Local
import Anchor11Angle
import Orbit11Audit

/-! A strictly shortened endpoint test and a strict loss on the entire deleted interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open SharpGap
variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h a b c u : ℝ}

theorem gaussian_anchor11_fraction (ha : 1 < α) (hα : α ≤ 1.25) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p)
    (L : Orbit11Levels p 1 1 1 a b c) (hh : h ≤ log 2) :
    1/20 < orbit11Fraction 1 α a b c := by
  obtain ⟨i,hi⟩ := L.exists_a
  obtain ⟨j,hj⟩ := L.exists_c
  obtain ⟨k,hk⟩ := L.exists_b (by decide)
  have h3 : 2 < (positiveMasses p).card := by rw [L.three (by decide)]; decide
  have hcp := L.pos.trans_eq hj.symm
  have hcb := hj.trans_lt (L.low.trans_eq hk.symm)
  have hba := hk.trans_lt (L.top.trans_eq hi.symm)
  have hq := gaussian_anchor11_q ha hα hp he hm h3 (by linarith only [hh,hcp]) hcp hcb hba
  rw [hk,hj] at hq
  have hij : i ≠ j := fun e => (hcb.trans hba).ne (congrArg p e.symm)
  have hik : i ≠ k := fun e => hba.ne (congrArg p e.symm)
  have hkj : k ≠ j := fun e => hcb.ne (congrArg p e.symm)
  have hs' := anchor11_support hcp hcb hba L.size
  have hn := sum_positiveSupport hp
  have hr : ∑ i ∈ positiveSupport p, p i ^ α = ∑ i, p i ^ α := by
    apply Finset.sum_filter_of_ne
    intro l _ hl
    by_contra! h
    have hu' := le_antisymm h (hp.1 l)
    exact hl (hu' ▸ Real.zero_rpow (by linarith only [ha] : α ≠ 0))
  rw [hs',Finset.sum_insert (by simp [hik,hij]),Finset.sum_insert (by simp [hkj]),
    Finset.sum_singleton,← add_assoc,hi,hk,hj] at hn hr
  apply anchor11_angle ha hα L.pos L.low L.top hn hq.le
  rw [hr,(entropy_fiber_eq_power hp ha h).mp he,anchor11_power_exp,exp_le_exp]
  exact mul_le_mul_of_nonpos_left hh (sub_neg.mpr ha).le

theorem gaussian_anchor11_winner (S : Orbit11Strip false n 1 1 1 h)
    (ha : 1 < α) (hα : α ≤ 1.25) (hh : h ≤ log 2) (hu : u ∈ Ioo (0:ℝ) 1)
    (he : orbit11Track 1 1 1 α h u = orbit11Answer false n α h) :
    1/20 < u := by
  have R := S.winner_root ha (by decide) hu he
  obtain ⟨a,b,c,L,eq⟩ := R.identify ha S.1
  have ht : orbit11Point α h u S.1 = orbit11Law α h u S.1 := by
    rw [orbit11Point,if_neg (by decide : (1:ℕ) ≠ 0),
      orbit11_direct_scale R.shape ha (R.scale ha)]
    rfl
  have ho : Orbit11Opt false α h (orbit11Law α h u S.1) :=
    (orbit11_opt_iff ha).mpr ⟨_,_,_,S,u,hu,he,Equiv.refl _,ht.symm⟩
  obtain ⟨hp,hE,hm⟩ := ho
  have hl : IsLocalMinOn gaussianWidth (full10Face α h (orbit11Law α h u S.1))
      (orbit11Law α h u S.1) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  exact (gaussian_anchor11_fraction ha hα hp hE hl L hh).trans_eq eq.symm

theorem gaussian_anchor11_strict (S : Orbit11Strip false n 1 1 1 h)
    (ha : 1 < α) (hα : α ≤ 1.25) (hh : h ≤ log 2) (hu : u ∈ Ioc (0:ℝ) (1/20)) :
    orbit11Answer false n α h < orbit11Track 1 1 1 α h u := by
  have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨hu.1,hu.2.trans_lt (by norm_num)⟩
  obtain ⟨hp,he,hw⟩ := S.feasible ha hu'
  exact lt_of_le_of_ne ((orbit11_min_bound ha hp he).trans_eq hw)
    (fun e => (gaussian_anchor11_winner S ha hα hh hu' e.symm).not_le hu.2)

theorem gaussian_anchor11_test (ha : 1 < α) (hα : α ≤ 1.25) (hh : h ≤ log 2) :
    Orbit11Obstacle α h ↔ h ∈ Ioo 0 (log 3) ∧
      ∃ u ∈ Ioo (1/20:ℝ) 1, orbit11Track 1 1 1 α h u ≤ orbit11End3 α h := by
  have ht' := sweep11_end (α := α) (h := h) ha (fun e => (e.not_le hα).elim)
  constructor
  · intro ho
    have hh' := (ht'.mp ho).1
    have he := (sweep11_transfer ha hα).mp ho
    obtain ⟨_,hp⟩ := sweep11_row ha hα he
    obtain ⟨S,ht⟩ := (orbit11_pattern_iff ha).mp hp
    obtain ⟨u,hv,hE⟩ := (S.has_winner ha le_rfl le_rfl).mp ht
    refine ⟨hh',u,⟨gaussian_anchor11_winner S ha hα hh hv hE,hv.2⟩,?_⟩
    rw [hE]
    exact (orbit11_three_end hh').mp (orbit11_min_benchmark ha)
  rintro ⟨hh',u,hv,ht⟩
  exact ht'.mpr ⟨hh',u,⟨lt_trans (by norm_num) hv.1,hv.2⟩,ht⟩

end Selection
