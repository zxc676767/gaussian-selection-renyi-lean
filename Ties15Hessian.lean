import Ties15Triple
import Ties15Jet

noncomputable section
open Set Filter Complex
open scoped Topology
namespace Selection

def ties15N (a : Space15 → Disk12Data) (p : Space15) := disk12HN p.1 p.2 (a p)

structure Jets15 (U : Set Space15) (a : Space15 → Disk12Data) : Prop where
  x : ∀ p ∈ U, p ≠ 0 → p.1 = 0 →
    Split15 (fun z => a (line15 p split15X z))
  y : ∀ p ∈ U, p ≠ 0 → p.2 = 0 →
    Split15 (fun z => (a (line15 p split15Y z)).relabeled 1 2 0)
  z : ∀ p ∈ U, p ≠ 0 → p.1+p.2 = 0 →
    Split15 (fun z => (a (line15 p split15Z z)).relabeled 0 2 1)

variable {U : Set Space15} {a : Space15 → Disk12Data}

theorem Jets15.remove (hj : Jets15 U a) (ho : IsOpen U) (hf : Regular15 U (ties15N a)) :
    ∃ F, Regular15 U F ∧ ∀ p ∈ U, disk12W p.1 p.2 ^ 3 * F p = ties15N a p := by
  refine ties15_triple ho hf (regular15_cube ho hf ?_) (regular15_cube ho hf ?_)
    (regular15_cube ho hf ?_)
  · intro p hp hn he
    change p.1 = 0 at he
    have h := hj.x p hp hn he
    have eq : (fun z => ties15N a (line15 p split15X z)) =
        fun z => disk12HN z (p.2-z/2) (a (line15 p split15X z)) := by
      funext z
      unfold ties15N
      congr 1
      · change p.1+z*1 = z
        rw [he,zero_add,mul_one]
      · change p.2+z*(-1/2) = p.2-z/2
        ring
    refine ⟨?_,by rw [eq]; exact h.deriv_zero p.2⟩
    filter_upwards [h.odd p.2] with z hz
    rw [congrFun eq (-z),congrFun eq z]
    exact hz
  · intro p hp hn he
    change p.2 = 0 at he
    have h := hj.y p hp hn he
    have eq : (fun z => ties15N a (line15 p split15Y z)) =
        fun z => disk12HN z (-p.1-z/2) ((a (line15 p split15Y z)).relabeled 1 2 0) := by
      funext z
      unfold ties15N
      rw [←ties15_cycle]
      congr 1
      · change p.2+z*1 = z
        rw [he,zero_add,mul_one]
      · change -(p.1+z*(-1/2)+(p.2+z*1)) = -p.1-z/2
        rw [he]
        ring
    refine ⟨?_,by rw [eq]; exact h.deriv_zero (-p.1)⟩
    filter_upwards [h.odd (-p.1)] with z hz
    rw [congrFun eq (-z),congrFun eq z]
    exact hz
  · intro p hp hn he
    change p.1+p.2 = 0 at he
    have h := hj.z p hp hn he
    let A := fun z => (a (line15 p split15Z z)).relabeled 0 2 1
    have eq : (fun z => ties15N a (line15 p split15Z z)) =
        fun z => -disk12HN z (-p.2-z/2) (A z) := by
      funext z
      unfold ties15N A
      rw [←neg_neg (disk12HN _ _ _),←ties15_flip]
      congr 2
      · change p.1+z*(1/2)+(p.2+z*(1/2)) = z
        linear_combination he
      · change -(p.2+z*(1/2)) = -p.2-z/2
        ring
    constructor
    · filter_upwards [h.odd (-p.2)] with z hz
      rw [congrFun eq (-z),congrFun eq z]
      exact congrArg Neg.neg hz
    · rw [eq,deriv.neg]
      exact neg_eq_zero.mpr (h.deriv_zero (-p.2))

end Selection
