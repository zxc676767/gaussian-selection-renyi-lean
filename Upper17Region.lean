import Upper17Stop
import Upper17Edge
import Bound11Closed
import Bound11Global
import NearClassification

noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} [NeZero n] {α h D : ℝ}

theorem upper17_first (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (ht : ∀ p : Fin n → ℝ, Orbit11Opt true α h p → (positiveMasses p).card ≤ 2)
    {d : ℕ} (hd : 0 < d) :
    upper16All n α h d = {p : Fin n → ℝ | Orbit11Opt true α h p} := by
  apply upper17_at ha hh hd
  rintro ⟨k,l⟩ hr u ⟨hl,hu,he⟩
  have H := ((fill15_slots hh.2).mpr ⟨hr,rfl⟩).1.1
  obtain ⟨_,_,_,L⟩ := upper17_levels ha hh hr H hu
  have hp : Orbit11Opt true α h (orbit11Point α h u H) :=
    (fill15_upper ha hh).mpr ⟨k,l,hr,H,u,hu,he,Equiv.refl _,rfl⟩
  exact (hl.ne' (L.no_middle (ht _ hp))).elim

/-- Parameter regions with a certified single-layer answer. -/
def Upper17Region (n : ℕ) (α h : ℝ) : Prop :=
  n ≤ 2 ∨ triadOrder ≤ α ∨ (n ≠ 3 ∧ 1.23 ≤ α) ∨
    (n = 3 ∧ bound11Floor α ≤ h) ∨ ∃ D, DenseWindow n α h D

theorem upper17_region_shape (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (hr : Upper17Region n α h) (p : Fin n → ℝ) (hp : Orbit11Opt true α h p) :
    (positiveMasses p).card ≤ 2 := by
  obtain ⟨hp,he,hm⟩ := hp
  simp only [if_true] at hm
  rcases hr with hn|ht|⟨hn,ht⟩|⟨rfl,hb⟩|⟨D,hw⟩
  · have hc : (positiveMasses p).card ≤ n := by
      unfold positiveMasses
      exact Finset.card_image_le.trans (by simpa using (positiveSupport p).card_le_univ)
    exact hc.trans hn
  · exact (((gaussian_bound11_extrema ht hp he).2 hh.1).mp hm).2.1
  · exact (slide11_phase_max_shape ha hh.1 slide11_closed ht
      (fun e => (hn e).elim) hp he hm).2.1
  · rcases lt_or_ge α triadOrder with hl|hl
    · exact (smallEnd_no_repeat (bound11_max_shape ha hl hb hp he hm)).1
    exact (((gaussian_bound11_extrema hl hp he).2 hh.1).mp hm).2.1
  exact (hw.max_shape hp he hm).1

theorem upper17_one_layer (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (hr : Upper17Region n α h) {d : ℕ} (hd : 0 < d) :
    upper16All n α h d = {p : Fin n → ℝ | Orbit11Opt true α h p} :=
  upper17_first ha hh (upper17_region_shape ha hh hr) hd

theorem upper17_region_finite (ha : 1 < α) (hr : Upper17Region n α h) :
    {p : Fin n → ℝ | Orbit11Opt true α h p}.Finite := by
  by_cases hh : h ∈ Ioo 0 (log n)
  · rw [←upper17_one_layer ha hh hr (Nat.zero_lt_succ 0)]
    exact upper16_finite _ _ _ _
  exact upper17_edge ha hh

end Selection