import Run18RareLower
import Run18RareTail

noncomputable section
open Real MeasureTheory Set
namespace Selection

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {i : Fin n} {c : ℝ}

theorem Floor18Atom.rare18_binary (s : Floor18Atom p i c) (hn : n = 2) :
    bin18G (p i) ≤ gaussianWidth p := by
  have hd : 1 < n := by omega
  obtain ⟨r,hr⟩ := rare18_erase hd i
  obtain ⟨a,ha⟩ := mix18_price s.law (show Active p id from ⟨s.pos,fun _ _ => rfl⟩)
  have hb := (s.mass hd).1
  have hj : (Finset.univ.erase i).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,hn]
  obtain ⟨j,he⟩ := Finset.card_eq_one.mp hj
  have hji := (Finset.mem_erase.mp (show j ∈ Finset.univ.erase i by simp [he])).1
  have hl : (fun x : Fin n → ℝ => x j+a j) ≤ mix18Top r a := by
    intro x
    have h := le_topValue (fun k => x (r k)+a (r k)) j
    rw [hr.fix j hji] at h
    exact h
  have hx := (canonical_scores n).1 j
  have ht : Integrable (fun x => x j+a j) (gaussianSpace n) := hx.add (integrable_const _)
  have hu : a j ≤ mix18Mean r a := by
    have h := integral_mono ht (mix18_top_int r a) hl
    rw [integral_add hx (integrable_const _),gaussianMean (canonical_map n j)] at h
    simpa [integral_const,mix18Mean] using h
  have hh : value18A i a = a j := by simp [value18A,he,hn]
  rw [ha,s.charge hd a,hh]
  change _ ≤ (∫ x, bin18Max a x ∂gaussianSpace n) - _
  linarith only [hr.price a hb,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hb.2.le)]

theorem Floor18Atom.rare18_row (s : Floor18Atom p i c) (hn : 1 < n) (hh : 1/2 ≤ p i) :
    (1-p i)*(barrier18K (n-1)+rare18L (1-p i)-8) ≤ gaussianWidth p := by
  have hb := (s.mass hn).1
  have h := rare18_profile hb hh
  rcases lt_or_eq_of_le (show 2 ≤ n by omega) with hl|hl
  · linarith only [h,s.rare18_lower hl]
  have hk : barrier18K (n-1) = 0 := by simp [barrier18K,←hl]
  rw [hk]
  linarith only [h,s.rare18_binary hl.symm,hb.2]

end Selection
