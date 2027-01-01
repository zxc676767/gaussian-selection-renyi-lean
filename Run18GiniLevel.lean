import Run18GiniBand
import Run18RaceFit

/-! A tail parameter that is controlled also when the entropy exceeds log 2. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

structure Gini18Level (b h : ℝ) : Prop where
  order : b ∈ Ioc (0:ℝ) 1
  level : 0 < h
  small : b*h ≤ 1

variable {n m : ℕ} {p : Fin n → ℝ} {i : Fin n} {b c h d : ℝ}

theorem gini18_orient (s : Floor18Atom p i c) (hn : 1 < n) :
    ∃ (j : Fin n) (v : ℝ), Floor18Atom p j v ∧ v ≤ 1/2 := by
  by_cases hc : c ≤ 1/2
  · exact ⟨i,c,s,hc⟩
  have hk : n = 2 := by
    by_contra hk
    exact hc (s.gini18_many (by omega))
  have hm := (s.mass hn).2
  rw [show n-1 = 1 by omega,Nat.cast_one,one_mul] at hm
  have hu : ∃ j : Fin n, j ≠ i := by
    haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    exact exists_ne i
  obtain ⟨j,hj⟩ := hu
  refine ⟨j,p i,⟨s.law,s.pos,s.pos i,?_⟩,by linarith only [hm,hc]⟩
  intro k hkj
  rw [show k = i by omega]

theorem gini18_range (s : Gini18Level b h) (hd : 0 < d) (hh : d ≤ 1)
    (hu : rare18Q b h ≤ d*(floor18A (rare18T b d + floor18U m b)+b)) :
    rare18T b d ∈ Icc 0 (max (rare18T b h) 0+rare18Error b) := by
  have hb := s.order.1
  have hp := s.level
  have ht : 1+b*h ≤ 2 := by linarith only [s.small]
  have he := (rare18_charge hb hp).2.1.trans hu
  have hv : d*(floor18A (rare18T b d + floor18U m b)+b) ≤ d*2 :=
    mul_le_mul_of_nonneg_left (by linarith only [floor18_a_one (rare18T b d + floor18U m b),s.order.2]) hd.le
  have hw := (div_le_iff₀ (show 0 < 1+b*h by positivity)).mp (he.trans hv)
  have hj : b*h ≤ d*4 := by
    linarith only [hw,mul_le_mul_of_nonneg_left ht (show 0 ≤ d*2 by positivity)]
  have hl := log_le_log (mul_pos hb hp) hj
  rw [log_mul hb.ne' hp.ne',log_mul hd.ne' (by norm_num)] at hl
  refine ⟨mul_nonneg_of_nonpos_of_nonpos (by linarith only [hb]) (log_nonpos hd.le hh),?_⟩
  apply le_trans _ (add_le_add (le_max_left (rare18T b h) 0) (le_refl (rare18Error b)))
  unfold rare18T rare18Error
  linarith only [mul_le_mul_of_nonneg_left hl hb.le]

end Selection
