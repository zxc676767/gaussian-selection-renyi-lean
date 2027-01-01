import Run18ValueMax
import Orbit12Order
import Orbit12Length
import TwoLevelGrid

/-! A linear parametrization of the one-leader path. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection


def scan18Law (n : ℕ) (z : ℝ) :=
  rankedMass n 1 (n-1) z ((1-z)/(n-1:ℕ))

def scan18Interval (n : ℕ) : Set ℝ := Ioo (1/(n:ℝ)) 1

variable {n : ℕ} {z : ℝ}

theorem scan18_cont (n : ℕ) : Continuous (scan18Law n) := by
  apply continuous_pi
  intro i
  simp only [scan18Law,rankedMass]
  split_ifs <;> fun_prop

theorem scan18_mass (hn : 1 < n) (hz : z ∈ scan18Interval n) :
    Law (scan18Law n z) ∧ TwoPattern (scan18Law n z) 1 (n-1) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl : 0 < (↑(n-1 : ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have he : (↑(n-1 : ℕ):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hs : (1-z)/(↑(n-1 : ℕ):ℝ) < z := by
    rw [div_lt_iff₀ hl,he]
    linarith only [(div_lt_iff₀ hp).mp hz.1]
  have h := rankedMass_two (by omega : 1+(n-1) ≤ n)
    (div_pos (sub_pos.mpr hz.2) hl) hs
  refine ⟨h.total.mpr ?_,⟨_,_,h⟩⟩
  rw [Nat.cast_one,mul_div_cancel₀ _ hl.ne']
  ring

theorem scan18_index {a h : ℝ} (ha : 1 < a) (hh : h ∈ Ioo 0 (log n)) :
    ∃ z ∈ scan18Interval n, entropy a (scan18Law n z) = h := by
  have h₀ : (1:ℝ) < n := (log_pos_iff (Nat.cast_nonneg n)).mp (hh.1.trans hh.2)
  have hn : 1 < n := by exact_mod_cast h₀
  have hi : twoIndex n h (1,n) := ⟨Nat.zero_lt_one,hn.le,le_rfl,
    Or.inr ⟨by simpa only [Nat.cast_one,log_one] using hh.1,hh.2⟩⟩
  obtain ⟨p,⟨hp,x,y,ht⟩,_⟩ := twoIndex_realized ha hi
  obtain ⟨z,hz,hx,hy⟩ := ht.root (by decide) (by omega) ha hp.1 hp.2.1
  have hn' : (1:ℝ) + ↑(n-1 : ℕ) = n := by exact_mod_cast (show 1+(n-1)=n by omega)
  have hh' := hz.1
  rw [Nat.cast_one,hn'] at hh'
  rw [Nat.cast_one,div_one] at hx
  refine ⟨z,hh',?_⟩
  have he := ht.ranked hp.2.2.2
  rw [hx,hy] at he
  rw [scan18Law,←he]
  exact hp.2.1

end Selection
