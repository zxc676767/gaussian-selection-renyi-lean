import Run18WideWindowHigh
import Run18WideWindowLow
import Run18WideWindowFirst

/-! At every positive entropy the complete set of optimal support sizes through any fixed rank is given by the strict and weak counts. The last threshold characterizes the existence of a small winner. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem widewindow18_result (r : ℕ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, StrictMono (ratewindow18H (r+2) u) ∧
      ∀ n ≥ r+2, ∀ h > (0:ℝ),
      ((∃ k ∈ trsupp18Sizes n u h, k ≤ r+2) ↔ h ≤ rateuniversal18H r u) ∧
      (trsupp18Sizes n u h ∩ Iic (r+2) = ratewindow18Set (r+2) u h ∩ Iic (r+2)) ∧
      (h ≤ rateuniversal18H r u → tinytable18Law n (r+2) u h) := by
  filter_upwards [widewindow18_high r,widewindow18_low r,ratewindow18_table (r+2)]
    with u hh hl ht
  refine ⟨ht.1,?_⟩
  intro n hn h hp
  rcases le_or_gt h (rateuniversal18H r u) with he|he
  · have hi := hl h hp he n hn
    have hw := hi.2.2.1
    refine ⟨⟨fun _ => he,fun _ => ?_⟩,by rw [hw],fun _ => hi⟩
    rw [hw]
    exact widewindow18_first r he
  obtain ⟨hw,hb⟩ := hh h hp he
  refine ⟨⟨?_,fun hz => (he.not_le hz).elim⟩,?_,fun hz => (he.not_le hz).elim⟩
  · rintro ⟨k,hk,hk'⟩
    exact ((hb n hn k hk).not_le hk').elim
  rw [hw]
  ext k
  constructor
  · exact fun hk => ((hb n hn k hk.1).not_le hk.2).elim
  intro hk
  have hz := mem_singleton_iff.mp hk.1
  have hz' := mem_Iic.mp hk.2
  omega

end Selection
