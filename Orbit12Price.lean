import Orbit12Uniform
import Rank8Global
import VariationFace

/-! Lower slope at a small-end law with a vanishing last mass. -/
noncomputable section
open Real Set
namespace Selection
variable {n k : ℕ} {α h x z L A C : ℝ} {p c : Fin n → ℝ}

def orbit12Floor (n : ℕ) (L : ℝ) := 1/2 * gaussianPhi (-L) ^ n

theorem orbit12_floor_pos (n : ℕ) (L : ℝ) : 0 < orbit12Floor n L :=
  mul_pos (by norm_num) (pow_pos (gaussianPhi_pos _) _)

theorem orbit12_floor_le (p : Fin n → ℝ) (L : ℝ) :
    orbit12Floor n L ≤ 1/2 * gaussianPhi (-L) ^ ((positiveSupport p).card-1) := by
  have hn : (positiveSupport p).card ≤ n := by simpa using (positiveSupport p).card_le_univ
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (gaussianPhi_pos _).le (gaussianPhi_lt_one _).le (by omega))
    (by norm_num)

theorem TwoMass.price12 (T : TwoMass p k 1 x z) (hp : Law p)
    (hx : ∀ i, p i = x → c i = A) (hz : ∀ i, p i = z → c i = C) :
    ∑ i, p i * c i = (1-z)*A + z*C := by
  have he := T.total.mp hp
  rw [Nat.cast_one,one_mul] at he
  let f := fun t : ℝ => if t=x then x*A else if t=z then z*C else 0
  have hf : f 0 = 0 := by simp [f,T.1.ne,T.px.ne]
  have hg : ∀ i, p i * c i = f (p i) := by
    intro i
    rcases T.2.2.2.2 i with h|h|h
    · simp [hx i h,h,f]
    · simp [hz i h,h,f,T.2.1.ne]
    rw [h,zero_mul,hf]
  simp_rw [hg]
  rw [T.sum f hf]
  simp only [f,if_true,if_neg T.2.1.ne,Nat.cast_one,one_mul]
  rw [←mul_assoc,show (k:ℝ)*x = 1-z by linarith only [he]]

theorem TwoMass.uniform12 (T : TwoMass p k 1 x z) (hk : 0 < k) :
    ∃ q : Fin n → ℝ, Law q ∧ (positiveSupport q).card = k ∧
      (∀ i, 0 < q i → p i = x) ∧ ∀ i, 0 < q i → q i = (k:ℝ)⁻¹ := by
  let q := fun i => if p i = x then (k:ℝ)⁻¹ else 0
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hs (i) : 0 < q i ↔ p i = x := by
    by_cases he : p i = x
    · simp [q,he,hk']
    simp [q,he]
  have hu : positiveSupport q = massClass p x := by
    ext i
    rw [mem_positiveSupport,mem_massClass,hs]
  have hh : (positiveSupport q).card = k := by rw [hu,T.2.2.1]
  have hv (i) (hi : 0 < q i) : q i = (k:ℝ)⁻¹ := if_pos ((hs i).mp hi)
  have hn (i) : 0 ≤ q i := by unfold q; split <;> positivity
  refine ⟨q,⟨hn,?_⟩,hh,fun i => (hs i).mp,hv⟩
  have he : ∑ i ∈ positiveSupport q, q i = ∑ i, q i := by
    apply Finset.sum_filter_of_ne
    intro i _ hi
    exact (hn i).lt_of_ne hi.symm
  rw [←he,Finset.sum_congr rfl (show ∀ i ∈ positiveSupport q, q i = (k:ℝ)⁻¹ from
    fun i hi => hv i (mem_positiveSupport.mp hi)),Finset.sum_const,nsmul_eq_mul,hh,
    mul_inv_cancel₀ hk'.ne']

variable [NeZero n]

theorem PriceSolution.bound12 (hs : PriceSolution α h p c) {q : Fin n → ℝ}
    (hq : Law q) (hsup : ∀ i, 0 < q i → 0 < p i) :
    gaussianWidth q + ∑ i, q i * c i ≤ gaussianWidth p + ∑ i, p i * c i := by
  obtain ⟨r,hr⟩ := active_exists hs.law
  have he := hs.variation_attain hr
  have hw := width_le_containing_face (canonical_scores n).1 hq hr hsup c
  rw [he,cost,sub_add_cancel]
  exact le_sub_iff_add_le.mp hw

theorem PriceSolution.gap12 (hs : PriceSolution α h p c)
    (T : TwoMass p k 1 x z) (hk : 0 < k) (hz : z < orbit12Floor n L)
    (ha : 1 < α) :
    orbit11UniformWidth k + z*L < gaussianWidth p := by
  obtain ⟨a,b,_,hv⟩ := hs.price
  let A := b+a*x^(α-1)
  let C := b+a*z^(α-1)
  have hx (i) (hi : p i = x) : c i = A := by
    rw [(hv i (T.px.trans_eq hi.symm)).2,hi]
  have hz' (i) (hi : p i = z) : c i = C := by
    rw [(hv i (T.1.trans_eq hi.symm)).2,hi]
  have hAC : L < A-C := by
    by_contra! h
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (massClass p z).card by rw [T.2.2.2.1];decide)
    have he := mem_massClass.mp hi
    have hi' := T.1.trans_eq he.symm
    have hL : 0 < L := by
      obtain ⟨j,hj⟩ := Finset.card_pos.mp
        (show 0 < (massClass p x).card by rw [T.2.2.1];exact hk)
      have hj' := mem_massClass.mp hj
      have hh := hs.ordered ha hi' (he.trans_lt (T.2.1.trans_eq hj'.symm))
      rw [hz' i he,hx j hj'] at hh
      linarith only [hh,h]
    have hb (j) (hj : 0 < p j) : -L ≤ c i-c j := by
      rw [hz' i he]
      rcases T.2.2.2.2 j with e|e|e
      · rw [hx j e];linarith only [h]
      · rw [hz' j e];linarith only [hL]
      exact (hj.ne' e).elim
    exact hz.not_le (((orbit12_floor_le p L).trans (rank_mass_floor hi' hb)).trans_eq
      ((hs.mass _ hi').symm.trans he))
  obtain ⟨q,hq,hk',htop,hval⟩ := T.uniform12 hk
  have hh : entropy α q = log k := by
    rw [←hk',entropy_eq_log_support_iff hq ha]
    exact fun i hi => (hval i (mem_positiveSupport.mp hi)).trans (by rw [hk'])
  have hb := hs.bound12 hq (fun i hi => T.px.trans_eq (htop i hi).symm)
  have hsum : ∑ i, q i * c i = A := by
    calc
      _ = ∑ i, q i * A := by
        apply Finset.sum_congr rfl
        intro i _
        rcases (hq.1 i).eq_or_lt with h|h
        · simp [←h]
        rw [hx i (htop i h)]
      _ = A := by rw [←Finset.sum_mul,hq.2,one_mul]
  rw [hsum,T.price12 hs.law hx hz',orbit12_uniform_value ha hk hq hh hk'] at hb
  linarith only [hb,mul_lt_mul_of_pos_left hAC T.1]

end Selection
