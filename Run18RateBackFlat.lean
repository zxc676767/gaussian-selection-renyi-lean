import Run18RateConeBase
import Run18TraceCrossValue
import Run18LimitPeakBase
import Run18PeakPinBase

/-! A concrete equal-follower branch realizes the constant vector on the fixed simplex and inherits optimality from any flat maximizer. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

theorem rateback18_valid (n : ℕ) [NeZero n] (hu : 0 < u) (hh : h ∈ Ioo 0 (log 2)) :
    Law (trcross18P n u h) ∧ entropy (1+u) (trcross18P n u h) = h ∧
      ∀ k, trcross18P n u h k ≤ trcross18P n u h 0 := by
  obtain ⟨hy,he⟩ := trchart18_exact n hu hh
  exact ⟨tailcurve18_law hy,he,tailcurve18_leader hy⟩

theorem rateback18_flat (c : ℕ) (hp : 0 < m) (hl : Law (trcross18P (c+1) u h))
    (hs : 0 < ratemass18S (trcross18P (c+1) u h) 0 u) :
    ratecone18T (trcross18P (c+1) u h) 0 u m = limitpeak18Equal c m := by
  have hv := (ratecone18_set hp hl hs).2
  have hn : (c:ℝ)+1 ≠ 0 := by positivity
  simp only [ratecone18T,trcross18_delete,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at hv
  funext k
  rw [ratecone18T,trcross18_delete,limitpeak18Equal]
  exact (eq_div_iff hn).mpr (by rw [mul_comm]; exact hv)

theorem rateback18_best (hu : 0 < u) (hh : h ∈ Ioo 0 (log 2))
    (hf : peakpin18Flat c u h) {q : Fin (c+1+1) → ℝ} (hq : Law q)
    (he : entropy (1+u) q = h) : gaussianWidth q ≤ gaussianWidth (trcross18P (c+1) u h) := by
  obtain ⟨p,ho,hp⟩ := hf
  have ha := lt_add_of_pos_right (1:ℝ) hu
  obtain ⟨hy,hg⟩ := trchart18_exact (c+1) hu hh
  have ht := tailbr18_value (Nat.succ_pos c) le_rfl ha hh ho.1 ho.2.1 hp
  have hw := tailbr18_value (Nat.succ_pos c) le_rfl ha hh (tailcurve18_law hy) hg
    (tailcurve18_pattern hy)
  have hm : IsMaxOn gaussianWidth {r | Law r ∧ entropy (1+u) r = h} p := ho.2.2
  exact (isMaxOn_iff.mp hm q ⟨hq,he⟩).trans_eq (ht.trans hw.symm)

end Selection
