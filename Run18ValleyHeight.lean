import Run18ValleyValues

/-! Both heights used in the scalar obstruction can be obtained by
the same integral diagram as in the reversal test. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection


def valley18Last (n : ℕ) : ℝ → ℝ :=
  if hn : n = 0 then fun _ => 1 else
    letI : NeZero n := ⟨hn⟩
    orbit12Diagram (n+1) n

def valley18End (n : ℕ) : ℝ := valley18Last n (orbit11UniformWidth n)

def valley18Top (n : ℕ) : ℝ := orbit12Peak (valley18Last n) 0 (orbit11UniformWidth n)

variable {n : ℕ}

theorem valley18_last (hn : 0 < n) :
    EqOn (valley18Last n) (orbit12Cut (n+1) n) (Icc 0 (orbit11UniformWidth n)) := by
  letI : NeZero n := ⟨hn.ne'⟩
  rw [valley18Last,dif_neg hn.ne']
  exact orbit12_diagram (Nat.le_succ n)

theorem valley18_end (hn : 0 < n) : valley18End n = relay18End n :=
  valley18_last hn ⟨relay18_width hn (Nat.le_succ n),le_rfl⟩

theorem valley18_top (hn : 2 ≤ n) :
    valley18Top n = 1+envelope18Peak n ∧ 1+envelope18Peak n ≤ 24/17 := by
  have hp : 0 < n := by omega
  letI : NeZero n := ⟨hp.ne'⟩
  have he := valley18_last hp
  have hc := (orbit12_cut_continuous hp (Nat.le_succ n)).congr he
  have hw : 0 < orbit11UniformWidth n :=
    (relay18_width (by decide : 0 < 1) hp).trans_lt
      (orbit12_uniform_lt (by decide) (by omega : 1 < n))
  have hb (w) (h : w ∈ Icc 0 (orbit11UniformWidth n)) :
      valley18Last n w ∈ Icc (-2) 2 := by
    rw [he h]
    have hu := orbit12_cut_bounds hp (Nat.le_succ n) h.2
    exact ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  obtain ⟨x,hx,hm,h₁⟩ := orbit12_peak hw hc hb
  obtain ⟨y,hy,hm',h₂⟩ := envelope18_peak hn
  have hu := h₁ y hy
  rw [he hx,he hy,hm'] at hu
  rw [valley18Top,hm,he hx]
  exact ⟨le_antisymm (h₂ x hx) hu,hu.trans (orbit12_cut_bounds hp (Nat.le_succ n) hx.2).2⟩

end Selection
