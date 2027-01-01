import Run18DropThreshold

/-! A quantitative bracket. Only the final logarithmic mesh width is
lost in passing from a threshold test to the first integer dimension. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {b c ε : ℝ}

theorem Drop18Window.first (s : Drop18Window b ε) (hc : 2*ε ≤ c)
    (hu : floor18Z+c+3*ε ≤ dagger18Z) :
    IsLeast (drop18Dims b c) (drop18First b c) ∧
    floor18Z+c-2*ε < floor18U (drop18First b c) b ∧
    floor18U (drop18First b c) b < floor18Z+c+3*ε+2*b*log 2 := by
  have hp : 0 < c := by linarith only [s.err,hc]
  obtain ⟨hn,ht,_⟩ := rare18_mesh s.pos
  have hex := s.sufficient hp hu hn (hu.trans ht)
  let m := drop18First b c
  have hm : IsLeast (drop18Dims b c) m :=
    ⟨Nat.sInf_mem ⟨_,hex⟩,fun _ h => Nat.sInf_le h⟩
  have h1 : 1 < m := hm.1.1
  have hl : floor18U (m-1) b < floor18Z+c+3*ε := by
    by_cases hx : 1 < m-1
    · exact lt_of_not_ge fun h => (show m-1 < m by omega).not_le
        (hm.2 (s.sufficient hp hu hx h))
    rw [show m-1 = 1 by omega,floor18U,Nat.cast_one,log_one,mul_zero]
    linarith only [floor18_z_pos,hp,s.err]
  exact ⟨hm,s.necessary hc hm.1,sub_lt_iff_lt_add.mp ((floor18_mesh h1 s.pos).1.trans_lt hl)⟩

end Selection
