import Run18TailFlatLeader
import Fill15Final
import Orbit11Winners

/-! Every global minimum below log 2 has one leader and a nonempty block of equal positive followers. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

variable {a : ℝ} {d l : ℕ} {q : Fin (n+1) → ℝ} {S : Finset (Fin n)}

theorem tailflat18_pattern (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2))
    (ho : Orbit11Opt false a h p) (hj : ∀ k, p k ≤ p j) :
    ∃ l : ℕ, 0 < l ∧ l ≤ n ∧ TwoPattern p 1 l := by
  obtain ⟨k,l,hk,hn,x,y,ht⟩ := massPattern_small ho.1
    (gaussian15_global ha ho.1 ho.2.1 ho.2.2)
  have hx := tailflat18_top ht hk hj
  have hu := (tailflat18_head ho.1 ha ho.2.1 hh.2 hj).2
  have hs : massClass p x = {j} := by
    ext i
    rw [mem_massClass,Finset.mem_singleton]
    exact ⟨fun hi => Classical.byContradiction fun hne => (hu i hne).ne (hi.trans hx.symm),
      fun he => (congrArg p he).trans hx⟩
  have he : k = 1 := by rw [← ht.2.2.1,hs,Finset.card_singleton]
  subst k
  refine ⟨l,?_,by omega,x,y,ht⟩
  by_contra! hl
  have hz : l = 0 := by omega
  subst l
  have hc := ho.2.1.symm.trans (ht.emptyEntropy ho.1 ha)
  rw [Nat.cast_one,log_one] at hc
  exact hh.1.ne' hc

end Selection
