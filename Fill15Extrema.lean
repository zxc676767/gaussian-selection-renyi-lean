import Fill15Top
import Fill15Canon
import Orbit12Profile

noncomputable section
open Real Set
namespace Selection

def fill15Maximum (n : ℕ) (α h : ℝ) :=
  if h = 0 then 0 else if h = log n then orbit11UniformWidth n else fill15Upper n α h

variable {n : ℕ} [NeZero n] {α h : ℝ}

theorem fill15_maximum (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    fill15Maximum n α h = orbit11Answer true n α h := by
  obtain ⟨p,hp,he,hm⟩ := orbit11_max_achieved ha hh
  unfold fill15Maximum
  split
  next h0 =>
    rw [orbit11_max_answer ha hp he hm]
    exact (orbit12_vertex hp ((entropy_eq_zero_iff hp ha).mp (he.trans h0))).symm
  next h0 =>
    split
    next hl =>
      have heq := (entropy_eq_log_iff hp ha).mp (he.trans hl)
      have hu : p = nearUniform n := by
        funext i
        simpa only [nearUniform,one_div] using heq i
      rw [orbit11_max_answer ha hp he hm,hu,← orbit12_top_uniform]
      rfl
    next hl =>
      exact fill15_upper_value ha ⟨lt_of_le_of_ne hh.1 (Ne.symm h0),lt_of_le_of_ne hh.2 hl⟩

theorem fill15_extrema (han : Node12Analytic) (hc : Node12Rounding)
    (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    ∃ z, IsLeast (↑(list12Values (fill15Top n α h) α h) : Set ℝ) z ∧
      ∀ p : Fin n → ℝ, Law p → entropy α p = h →
        ((IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔ gaussianWidth p = z) ∧
         (IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔
           gaussianWidth p = fill15Maximum n α h)) := by
  obtain ⟨r,w,H⟩ := fill15_dimension han hc ha hh
  have hin : r ∈ list12Entries (fill15Top n α h) h := list12_entry.mpr w.1
  refine ⟨list12Endpoints α h r,⟨Finset.mem_image.mpr ⟨r,hin,rfl⟩,?_⟩,?_⟩
  · intro x hx
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
    exact w.2 s (list12_entry.mp hs)
  rw [fill15_maximum ha hh,← list12_upper_value]
  exact H

end Selection