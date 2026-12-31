import Slide11Sums
import Step11Bridge
import Cert8Line

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open Finset

def Quarter11Data (a : Cert8Box) (d : ℕ → Step11Data) :=
  ∀ i < 55, step11Strip a i 64 = d i

set_option maxHeartbeats 1500000 in
theorem quarter11_sums {d : ℕ → Step11Data} {a : Cert8Box} (hd : Quarter11Data a d) (k : ℕ) :
    (cert8BoxF sharp10Weights k a,cert8BoxM sharp10Weights k a,cert8BoxR sharp10Weights k a) =
      slide11Tail d k (55-k) := by
  have he : slide11Tail d k (55-k) =
      ∑ i ∈ range (55-k), ∑ j : Fin 64, sharp10Term a (k+i) j := by
    rw [slide11_range]
    refine sum_congr rfl fun i hi => ?_
    rw [← sharp10_strip_sum,step11_strip_eq,hd _ (by have := mem_range.mp hi; omega)]
  rw [he]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [Prod.fst_sum,Prod.snd_sum,sharp10Term,cert8BoxF,cert8BoxM,cert8BoxR,cert8BoxSum]

end Selection
