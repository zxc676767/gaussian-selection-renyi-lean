import Run18ContinuityCompact
import Run18ContinuityProfile
import Orbit11Labels

/-! A converging tail and Shannon entropy identify a unique limit triple. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {j m n : ℕ} {p : Fin n → ℝ} {x y z u : ℝ}

theorem continuity18_unique (hj : 0 < j) (m : ℕ) (hu : u ∈ Icc 0 (continuity18R j)) :
    ∀ q ∈ continuity18K j m, continuity18Map j m q = (continuity18B j u,0) →
      q = (continuity18A j u,u,0) := by
  rintro ⟨a,b,c⟩ ⟨hq,hle,hm⟩ he
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hc : c = 0 := congrArg Prod.snd he
  subst c
  simp only [continuity18Map,negMulLog_zero,mul_zero,add_zero,Prod.mk.injEq,and_true] at he
  change j*a+b+m*(0:ℝ) = 1 at hm
  change b ≤ a at hle
  have ha : a = continuity18A j b := (eq_div_iff hj'.ne').mpr (by linarith only [hm])
  have hb : b ∈ Icc 0 (continuity18R j) := by
    refine ⟨hq.1.2.1,(le_div_iff₀ (by positivity : 0 < (j:ℝ)+1)).mpr ?_⟩
    linarith only [hm,mul_le_mul_of_nonneg_left hle hj'.le]
  rw [ha] at he
  have hb' := (continuity18_mono hj).injOn hb hu he
  rw [ha,hb']

theorem continuity18_table (hp : Law p) (hl : Orbit11Levels p j 1 m x y z) :
    (x,y,z) ∈ continuity18K j m ∧
      continuity18Map j m (x,y,z) = (mix18H p,z) := by
  obtain ⟨i,hi⟩ := hl.exists_a
  have hx : x ≤ 1 := hi ▸ law_le_one hp i
  have hy := hl.top.le.trans hx
  have hz := hl.low.le.trans hy
  have hl' := hl.pos.trans hl.low
  constructor
  · refine ⟨⟨⟨(hl'.trans hl.top).le,hl'.le,hl.pos.le⟩,⟨hx,hy,hz⟩⟩,hl.top.le,?_⟩
    have hh := hp.2
    rw [hl.vector] at hh
    simpa only [Nat.cast_one,one_mul] using
      (hl.block.sum x y z (fun t => t) rfl).symm.trans hh
  rw [← trace18_H,hl.vector,trace18S,hl.block.sum x y z _ negMulLog_zero]
  simp only [continuity18Map,Nat.cast_one,one_mul]

end Selection
