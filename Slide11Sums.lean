import Slide11Kernel
import Cert8Line

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open Finset

theorem slide11_strip_range (a : Cert8Box) (i n : ℕ) :
    slide11Strip a i n = ∑ j ∈ range n, slide11Term a i ⟨j%64,Nat.mod_lt _ (by decide)⟩ := by
  induction n with
  | zero => simp [slide11Strip]
  | succ n ih => rw [slide11Strip,ih,sum_range_succ]

theorem slide11_strip_sum (a : Cert8Box) (i : ℕ) :
    slide11Strip a i 64 = ∑ j : Fin 64, slide11Term a i j := by
  rw [slide11_strip_range,Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (slide11Term a i) (Fin.ext (Nat.mod_eq_of_lt j.isLt))

theorem slide11_range (d : ℕ → Step11Data) (k n : ℕ) :
    slide11Tail d k n = ∑ i ∈ range n, d (k+i) := by
  induction n with
  | zero => simp [slide11Tail]
  | succ n ih => rw [slide11Tail,ih,sum_range_succ]

def Slide11Data (a : Cert8Box) (d : ℕ → Step11Data) :=
  ∀ i < 55, slide11Strip a i 64 = d i

set_option maxHeartbeats 1500000 in
theorem slide11_sums {d : ℕ → Step11Data} {a : Cert8Box} (hd : Slide11Data a d) (k : ℕ) :
    (cert8BoxF slide11W k a,cert8BoxM slide11W k a,cert8BoxR slide11W k a) =
      slide11Tail d k (55-k) := by
  have he : slide11Tail d k (55-k) =
      ∑ i ∈ range (55-k), ∑ j : Fin 64, slide11Term a (k+i) j := by
    rw [slide11_range]
    refine sum_congr rfl fun i hi => ?_
    rw [← slide11_strip_sum,hd _ (by have := mem_range.mp hi; omega)]
  rw [he]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [Prod.fst_sum,Prod.snd_sum,slide11Term,cert8BoxF,cert8BoxM,cert8BoxR,cert8BoxSum] <;> rfl

theorem Cert8In.slide11_slack {a : Cert8Box} {x y : ℝ} (h : Cert8In a x)
    (he : |x-y| ≤ 1/10^50) : Cert8In (slide11Slack a) y := by
  rw [show y = x + (y-x) by ring]
  apply h.add
  rw [abs_sub_comm] at he
  have h1 := abs_le.mp he
  norm_num [Cert8In, cert8DenX]
  constructor <;> linarith

end Selection
