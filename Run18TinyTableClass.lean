import Run18TinyLiftResult
import Run18TinyTableFinite

/-! One finite table yields the exact value reduction, both orbit classes, and their labeled cardinality. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def tinytable18Law (n d : ℕ) (u h : ℝ) :=
  let z := trrank18Rows (ratewindow18H d u) h
  StrictMono (ratewindow18H d u) ∧
  orbit11Answer false (d+1) (1+u) h = orbit11Answer false (n+1) (1+u) h ∧
  trsupp18Sizes n u h = ratewindow18Set d u h ∧
  tailzone18Valid n (1+u) h z ∧
  {p : Fin (n+1) → ℝ | Orbit11Opt false (1+u) h p} =
    tailtie18Orbit n z.1 (1+u) h ∪ tailtie18Orbit n z.2 (1+u) h ∧
  {p : Fin (n+1) → ℝ | Orbit11Opt false (1+u) h p}.ncard = tailzone18Total n z

theorem tinytable18_class [NeZero n] {d : ℕ} (hu : 0 < u) (hh : h ∈ Ioo 0 (log 2))
    (hd : 0 < d) (hn : d ≤ n) (ht : ordouter18Law d 1 u (ratewindow18H d u))
    (hb : ∀ p : Fin (n+1) → ℝ, Orbit11Opt false (1+u) h p →
      (positiveSupport p).card ≤ d+1) : tinytable18Law n d u h := by
  have hx : (2:ℝ) ≤ ↑(d+1:ℕ) := by exact_mod_cast (show 2 ≤ d+1 by omega)
  have hl := hh.2.trans_le (Real.log_le_log (by norm_num) hx)
  have hs := ht.2.2 h ⟨hh.1,hl⟩
  obtain ⟨he,hv,hz⟩ := tinylift18_result hu hh hn hs.1 hb
  have ha := lt_add_of_pos_right (1:ℝ) hu
  exact ⟨ht.1,he,hv.symm.trans (trsupp18_explicit hs),hz,
    tailzone18_set ha hz,tailzone18_count ha hz⟩

end Selection
