import LocalCutSecant

/-! The first four distinct levels bound the search interval, irrespective of
multiplicities or smaller levels. At the contact the Fisher bound is available. -/
noncomputable section
open Real Set
namespace Selection

theorem localCut_fourth {s : Finset ℝ} (hs : 3 < s.card) :
    ∃ a b c d : ℝ, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ d ∈ s ∧
      a < b ∧ b < c ∧ c < d ∧
      ∀ u, a < u → (s.filter fun q => u ≤ q).card ≤ 3 := by
  let f := s.orderIsoOfFin rfl
  let i : Fin s.card := ⟨s.card-4,by omega⟩
  let j : Fin s.card := ⟨s.card-3,by omega⟩
  let k : Fin s.card := ⟨s.card-2,by omega⟩
  let l : Fin s.card := ⟨s.card-1,by omega⟩
  refine ⟨f i,f j,f k,f l,(f i).2,(f j).2,(f k).2,(f l).2,
    f.strictMono (show i < j from Fin.mk_lt_mk.mpr (by omega)),
    f.strictMono (show j < k from Fin.mk_lt_mk.mpr (by omega)),
    f.strictMono (show k < l from Fin.mk_lt_mk.mpr (by omega)),?_⟩
  intro u hu
  have hsub : (s.filter fun q => u ≤ q) ⊆ ({(f j).val,(f k).val,(f l).val} : Finset ℝ) := by
    intro q hq
    obtain ⟨hmem,hqu⟩ := Finset.mem_filter.mp hq
    obtain ⟨r,hr⟩ := f.surjective ⟨q,hmem⟩
    have hi : i < r := by
      apply f.lt_iff_lt.mp
      rw [hr]
      exact hu.trans_le hqu
    have he : r = j ∨ r = k ∨ r = l := by
      simp only [Fin.lt_def, i] at hi
      simp only [Fin.ext_iff,j,k,l]
      omega
    rw [← show (f r).val = q from congrArg Subtype.val hr]
    rcases he with e|e|e <;> simp [e]
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) 1))

variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

theorem PriceSolution.localCut_triple (hs : PriceSolution α h p v) (ha : 1 < α)
    {i j k : Fin n} (hi : 0 < p i) (hij : p i < p j) (hjk : p j < p k)
    (hk : p k < gaussianJ p v 0) :
    let m := gaussianM p v
    let J := gaussianJ p v
    let β := α-1
    ∃ b ∈ Ioo (-v j) (-v i), secantNumerator (logGap J) m β b = 0 ∧
      ∃ t ∈ Ioo 0 b, IsMinOn (secantNumerator (logGap J) m β) (Icc 0 b) t ∧
        deriv m t = β*(m t)^2 ∧ log (1+β*t*m t)/β ≤ logGap J t ∧
        2*(deriv m t)^2 ≤ m t * deriv (deriv m) t := by
  obtain ⟨T,η,hf⟩ := hs.affine ha
  have hj := hi.trans hij
  have hk' := hj.trans hjk
  have hxy := priceGap_strict hf.order hf.mult (gaussianJ p v 0) hj hjk
  have hyz := priceGap_strict hf.order hf.mult (gaussianJ p v 0) hi hij
  have hx := priceGap_pos hf.order hf.mult hk' hk
  have he := (hf.stationary k hk').secant hf.order hf.mult hk
  have he' := (hf.stationary j hj).secant hf.order hf.mult (hjk.trans hk)
  have he'' := (hf.stationary i hi).secant hf.order hf.mult (hij.trans (hjk.trans hk))
  obtain ⟨hm,hc⟩ := gaussianM_smooth hs.law v
  have htr := Selection.localCut_triple hf.order (logGap_zero _ (hf.pos 0))
    (fun t _ => gaussianLogGap_deriv hs.law v t)
    (fun t _ => (hm t).hasDerivAt) (fun t _ => (hc t).hasDerivAt)
    (fun t _ => gaussianM_pos hs.law v t) hx hxy hyz
    (he.trans he'.symm) (he'.trans he''.symm)
  rw [hf.price_diff hj,hf.price_diff hi] at htr
  exact htr

theorem PriceSolution.four_prefix (hs : PriceSolution α h p v) (ha : 1 < α)
    (h4 : 3 < (positiveMasses p).card) :
    let m := gaussianM p v
    let J := gaussianJ p v
    let β := α-1
    ∃ i, 0 < p i ∧ ∃ b ∈ Ioo 0 (-v i), secantNumerator (logGap J) m β b = 0 ∧
      ((positiveMasses p).filter fun q => J (-b) ≤ q).card ≤ 3 ∧
      ∃ t ∈ Ioo 0 b, IsMinOn (secantNumerator (logGap J) m β) (Icc 0 b) t ∧
        deriv m t = β*(m t)^2 ∧ log (1+β*t*m t)/β ≤ logGap J t ∧
        2*(deriv m t)^2 ≤ m t * deriv (deriv m) t := by
  obtain ⟨a,b,c,d,ha',hb,hc,hd,hab,hbc,hcd,hr⟩ := localCut_fourth h4
  obtain ⟨i,hi,rfl⟩ := mem_positiveMasses.mp ha'
  obtain ⟨j,_,rfl⟩ := mem_positiveMasses.mp hb
  obtain ⟨k,_,rfl⟩ := mem_positiveMasses.mp hc
  obtain ⟨l,hl,rfl⟩ := mem_positiveMasses.mp hd
  obtain ⟨_,_,hf⟩ := hs.affine ha
  obtain ⟨u,hu,h0,t,ht,hm⟩ := hs.localCut_triple ha hi hab hbc
    (hcd.trans_le (hf.stationary l hl).2.1)
  have hq : p i < gaussianJ p v (-u) :=
    (hs.mass i hi).trans_lt (gaussianJ_strictMono hs.law v (by linarith [hu.2]))
  exact ⟨i,hi,u,⟨ht.1.trans ht.2,hu.2⟩,h0,hr _ hq,t,ht,hm⟩

end Selection
