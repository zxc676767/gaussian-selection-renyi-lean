import MaxSlopeChord
import MaxSlopePower

/-! A strict violation of the split inequality persists as a comparison
of price slopes along every calibrated nearby pair. Only the common
price at the limiting distribution is used for the fixed chord. -/
noncomputable section
open scoped Topology
open Real Filter
namespace Selection

theorem max_slope_bound {n : ℕ} [NeZero n] {p c : Fin n → ℝ} {α h T η : ℝ}
    {i j k : Fin n} (hs : PriceSolution α h p c) (ha : 1 < α)
    (hp : ∀ l, 0 < p l)
    (hf : AffinePricing (gaussianJ p c) p c (α-1) T η)
    (he : p i = p j) (hk : p i < p k)
    (hbad : 1 < T*((α-1)*(p i)^(α-1-1)*deriv (gaussianJ p c) (c i))) :
    ∀ᶠ z : (Fin n → ℝ) × (Fin n → ℝ) in 𝓝 (p,c),
      let u := z.1
      let v := z.2
      (∀ l, u l = gaussianJ p v (v l)) → u j < u i →
        (v i-v j)*((u k)^(α-1)-(u i)^(α-1)) < (v k-v i)*((u i)^(α-1)-(u j)^(α-1)) := by
  let β := α-1
  have hb : 0 < β := sub_pos.mpr ha
  have hci : c i = c j := by
    rw [(hf.price i (hp i)).2.2,(hf.price j (hp j)).2.2,he]
  have hki := hs.ordered ha (hp i) hk
  obtain ⟨L,D,_,hL,hD,hd,hl⟩ :=
    max_slope_room (mul_pos hb (rpow_pos_of_pos (hp i) (β-1))) hf.mult hbad
  rw [hci] at hL
  obtain ⟨a,b,hx,hpower⟩ := max_slope_power (hp i) hd
  have hxa : a < p j := he ▸ hx.1
  have hc : c k-c i = T*((p k)^β-(p i)^β) := by
    rw [(hf.price k (hp k)).2.2,(hf.price i (hp i)).2.2]
    unfold β
    ring
  have hg : (p k)^β-(p i)^β < (c k-c i)*(D*L) := by
    rw [hc]
    have hh := sub_pos.mpr (rpow_lt_rpow (hp i).le hk hb)
    linarith only [mul_lt_mul_of_pos_left hl hh]
  let F := 𝓝 (p,c)
  have hu (l : Fin n) : Tendsto (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.1 l) F (𝓝 (p l)) :=
    ((continuous_apply l).comp continuous_fst).continuousAt
  have hv (l : Fin n) : Tendsto (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.2 l) F (𝓝 (c l)) :=
    ((continuous_apply l).comp continuous_snd).continuousAt
  have hr (l : Fin n) :
      Tendsto (fun z : (Fin n → ℝ) × (Fin n → ℝ) => (z.1 l)^β) F (𝓝 ((p l)^β)) :=
    ((hasDerivAt_rpow_const (p := β) (Or.inl (hp l).ne')).continuousAt.tendsto).comp (hu l)
  have hcomp := ((hr k).sub (hr i)).eventually_lt (((hv k).sub (hv i)).mul_const (D*L)) hg
  filter_upwards [max_slope_lower (i := i) hs (hp j) hL,hcomp,
    (hu j).eventually (lt_mem_nhds hxa),(hu i).eventually (gt_mem_nhds hx.2),
    (hv i).eventually_lt (hv k) hki] with z hch hcmp hzj hzi hzk
  change (∀ l, z.1 l = gaussianJ p z.2 (z.2 l)) → z.1 j < z.1 i →
    (z.2 i-z.2 j)*((z.1 k)^β-(z.1 i)^β) < (z.2 k-z.2 i)*((z.1 i)^β-(z.1 j)^β)
  intro hu' hji
  obtain ⟨hv',hl'⟩ := hch hu' hji
  exact max_slope_cross (sub_pos.mpr hv') (sub_pos.mpr hzk) hD hl'
    (hpower (z.1 j) (z.1 i) hzj hji hzi) hcmp

end Selection
