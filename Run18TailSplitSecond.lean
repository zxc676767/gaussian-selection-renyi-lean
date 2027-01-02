import Run18TailSplitSharp
import Run18LowEndsMax

/-! A strict leader after deletion fixes the second singleton class in a maximizing law. -/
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

theorem BandTest18Pair.tail_first {i : Fin (n+1)} (H : BandTest18Pair p a h i j) :
    ∀ k, p k ≤ p i := by
  intro k
  by_cases hk : k = i
  · exact (congrArg p hk).le
  exact (H.rest k hk).trans H.lt.le

theorem BandTest18Pair.tail_second {i : Fin (n+1)} (H : BandTest18Pair p a h i j)
    (hs : tailsplit18Sharp (tailwidth18Y p i u)) :
    ∀ k, p k = p j → k = j := by
  obtain ⟨l,hl⟩ := hs
  have he : ∀ k, p k = p j → k = i.succAbove l := by
    intro k hk
    have hn : k ≠ i := fun e => H.lt.ne (hk.symm.trans (congrArg p e))
    obtain ⟨s,rfl⟩ := Fin.exists_succAbove_eq hn
    apply congrArg i.succAbove
    by_contra hne
    have hh : p (i.succAbove s) < p (i.succAbove l) :=
      (div_lt_div_iff_of_pos_right (centerlaw18_radius u)).mp (hl s hne)
    exact hh.not_le ((H.rest _ (i.succAbove_ne l)).trans_eq hk.symm)
  exact fun k hk => (he k hk).trans (he j rfl).symm

theorem tailsplit18_levels {i : Fin (n+1)} (hn : 3 ≤ n+1) (ha : 1 < a)
    (hh : h ∈ Ioo 0 (log 2)) (ho : Orbit11Opt true a h p)
    (H : BandTest18Pair p a h i j) (hs : tailsplit18Sharp (tailwidth18Y p i u)) :
    ∃ z, Orbit11Levels p 1 1 (n+1-2) (p i) (p j) z := by
  have hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy a q = h} p := ho.2.2
  obtain ⟨v,hv,hf⟩ := max_solution ha hh.1 (lowends18_entropy hn hh).2 ho.1 ho.2.1 hm
  have hc := hv.full10_three ha (hv.full10_window quad10_closed)
  exact H.three hn hf hc (fun _ he => H.unique he) (H.tail_second hs)

end Selection
