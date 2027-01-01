import Jump18Law
import TwoLevelRestrictedGaussian

/-! Beyond the cutoff entropy every minimizer is a permutation of
the small-end law, including at uniform endpoints. -/
noncomputable section
open Real Set
namespace Selection

variable {n d : ℕ} [NeZero n] [NeZero d] {a α h : ℝ}

theorem jump18_high_small (ha : 1 < a) (hh : a ≤ α)
    (hc : cut18Dim a ≤ d) (hl : log d < h)
    {p : Fin n → ℝ} (hp : List12RawMin α h p) : smallEnd p := by
  by_contra hs
  have hα := ha.trans_le hh
  have hn := (rank_min_law hα hp.1 hp.2.1 hp.2.2 hs).1.trans
    ((cut18_dim_le ha hh).trans hc)
  have ht := entropy_support_lower_bound hp.1 hα
  rw [hp.2.1] at ht
  exact hl.not_le ((le_log_iff_exp_le (Nat.cast_pos.mpr (NeZero.pos d))).mpr
    (Nat.ceil_le.mp (ht.trans hn)))

theorem jump18_high (ha : 1 < a) (hh : a ≤ α) (hc : cut18Dim a ≤ d)
    (hx : h ∈ Icc 0 (log n)) (hl : log d < h) :
    ∃ P : Fin n → ℝ, List12RawMin α h P ∧ Antitone P ∧ smallEnd P ∧
      (positiveSupport P).card = ⌈exp h⌉₊ ∧
      ∀ p : Fin n → ℝ, List12RawMin α h p ↔
        ∃ σ : Equiv.Perm (Fin n), p = P ∘ σ := by
  have hα := ha.trans_le hh
  obtain ⟨u,hu⟩ := orbit11_min_achieved hα hx
  have hs := jump18_high_small ha hh hc hl (p := u) hu
  obtain ⟨P,hp,he,ht,hk,hm,hall⟩ :=
    gaussian_P_orbit hα hx ⟨u,hu.1,hu.2.1,hs,hu.2.2⟩
  have ho : List12RawMin α h P := ⟨hp,he,hm⟩
  refine ⟨P,ho,ht,jump18_high_small ha hh hc hl ho,hk,?_⟩
  intro p
  constructor
  · intro hq
    exact hall p hq.1 hq.2.1 (jump18_high_small ha hh hc hl hq)
  rintro ⟨σ,rfl⟩
  exact ⟨law_permute hp σ,(entropy_permute α _ σ).trans he,
    isMinOn_iff.mpr fun r hr => (gaussianWidth_perm _ σ).trans_le (isMinOn_iff.mp hm r hr)⟩

end Selection

