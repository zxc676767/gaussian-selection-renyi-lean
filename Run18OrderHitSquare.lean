import Run18OrderHitTest

/-! A finite union over admissible ordered pairs. The auxiliary coordinates are projected out of a compact box. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b c s t : ℝ} {i j r : ℕ} {E : Set (ℕ × ℕ)}
variable [NeZero n]

def orderhit18Box (n : ℕ) (a c : ℝ) :=
  (Icc 0 (log n) ×ˢ Icc 0 (log n)) ×ˢ (Icc 0 (log n) ×ˢ Icc a c)

def orderhit18Cell (n i j : ℕ) (a c : ℝ) :=
  Prod.fst '' {p ∈ orderhit18Box n a c |
    orderhit18W n i j p.1.1 p.1.2 p.2.1 p.2.2 ≤ 0}

def orderhit18Pairs (n : ℕ) (E : Set (ℕ × ℕ)) :=
  {p : ℕ × ℕ | p ∈ E ∧ p.1 ≠ p.2 ∧ p.1 ∈ Icc 2 n ∧ p.2 ∈ Icc 2 n}

def orderhit18Region (n : ℕ) (E : Set (ℕ × ℕ)) (a c : ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < log n} ∩
    ⋃ ij ∈ orderhit18Pairs n E, orderhit18Cell n ij.1 ij.2 a c

theorem orderhit18_pairs (n : ℕ) (E : Set (ℕ × ℕ)) : (orderhit18Pairs n E).Finite :=
  ((finite_Icc 2 n).prod (finite_Icc 2 n)).subset (fun _ h => h.2.2)

omit [NeZero n] in
theorem orderhit18_mem : (x,y) ∈ orderhit18Region n E a c ↔
    0 < x ∧ x < y ∧ y < log n ∧ ∃ ij ∈ orderhit18Pairs n E,
      ∃ u ∈ Icc 0 (log n), ∃ b ∈ Icc a c, orderhit18W n ij.1 ij.2 x y u b ≤ 0 := by
  simp only [orderhit18Region,mem_inter_iff,mem_setOf_eq,mem_iUnion]
  constructor
  · rintro ⟨⟨hx,hxy,hy⟩,ij,hij,⟨⟨v,w⟩,u,b⟩,⟨hs,hw⟩,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨hx,hxy,hy,ij,hij,u,hs.2.1,b,hs.2.2,hw⟩
  rintro ⟨hx,hxy,hy,ij,hij,u,hu,b,hb,hw⟩
  exact ⟨⟨hx,hxy,hy⟩,ij,hij,((x,y),u,b),
    ⟨⟨⟨⟨hx.le,(hxy.trans hy).le⟩,⟨(hx.trans hxy).le,hy.le⟩⟩,hu,hb⟩,hw⟩,rfl⟩

end Selection
