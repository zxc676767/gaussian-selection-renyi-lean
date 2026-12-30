import MaxSlopeFace
noncomputable section
open scoped Topology
open Real Filter
namespace Selection

theorem top_slope_bound {n : ℕ} [NeZero n] {p c : Fin n → ℝ} {α h T η : ℝ}
    {i j k : Fin n} (hs : PriceSolution α h p c) (ha : 1 < α)
    (hi : 0 < p i)
    (hf : AffinePricing (gaussianJ p c) p c (α-1) T η)
    (he : p i = p j) (hk' : 0 < p k) (hk : p k < p i)
    (hbad : 1 < T*((α-1)*(p i)^(α-1-1)*deriv (gaussianJ p c) (c i))) :
    ∀ᶠ z : (Fin n → ℝ) × (Fin n → ℝ) in 𝓝 (p,c),
      let u := z.1
      let v := z.2
      (∀ l, 0 < p l → u l = gaussianJ p v (v l)) → u j < u i →
        (v i-v j)*((u i)^(α-1)-(u k)^(α-1)) < (v i-v k)*((u i)^(α-1)-(u j)^(α-1)) := by
  let β := α-1
  have hb : 0 < β := sub_pos.mpr ha
  have hj := hi.trans_eq he
  have hci : c i = c j := by
    rw [(hf.price i hi).2.2,(hf.price j hj).2.2,he]
  have hki := hs.ordered ha hk' hk
  obtain ⟨L,D,_,hL,hD,hd,hl⟩ :=
    max_slope_room (mul_pos hb (rpow_pos_of_pos hi (β-1))) hf.mult hbad
  rw [hci] at hL
  obtain ⟨a,b,hx,hpower⟩ := max_slope_power hi hd
  have hxa : a < p j := he ▸ hx.1
  have hc : c i-c k = T*((p i)^β-(p k)^β) := by
    rw [(hf.price k hk').2.2,(hf.price i hi).2.2]
    unfold β
    ring
  have hg : (p i)^β-(p k)^β < (c i-c k)*(D*L) := by
    rw [hc]
    have hh := sub_pos.mpr (rpow_lt_rpow hk'.le hk hb)
    linarith only [mul_lt_mul_of_pos_left hl hh]
  let F := 𝓝 (p,c)
  have hu (l : Fin n) : Tendsto (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.1 l) F (𝓝 (p l)) :=
    ((continuous_apply l).comp continuous_fst).continuousAt
  have hv (l : Fin n) : Tendsto (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.2 l) F (𝓝 (c l)) :=
    ((continuous_apply l).comp continuous_snd).continuousAt
  have hr (l : Fin n) (hl : 0 < p l) :
      Tendsto (fun z : (Fin n → ℝ) × (Fin n → ℝ) => (z.1 l)^β) F (𝓝 ((p l)^β)) :=
    ((hasDerivAt_rpow_const (p := β) (Or.inl hl.ne')).continuousAt.tendsto).comp (hu l)
  have hcomp := ((hr i hi).sub (hr k hk')).eventually_lt (((hv i).sub (hv k)).mul_const (D*L)) hg
  filter_upwards [max_face_slope_lower (i := i) hs hj hL,hcomp,
    (hu j).eventually (lt_mem_nhds hxa),(hu i).eventually (gt_mem_nhds hx.2),
    (hv k).eventually_lt (hv i) hki] with z hch hcmp hzj hzi hzk
  change (∀ l, 0 < p l → z.1 l = gaussianJ p z.2 (z.2 l)) → z.1 j < z.1 i →
    (z.2 i-z.2 j)*((z.1 i)^β-(z.1 k)^β) < (z.2 i-z.2 k)*((z.1 i)^β-(z.1 j)^β)
  intro hu' hji
  obtain ⟨hv',hl'⟩ := hch (hu' i hi) (hu' j hj) hji
  exact max_slope_cross (sub_pos.mpr hv') (sub_pos.mpr hzk) hD hl'
    (hpower (z.1 j) (z.1 i) hzj hji hzi) hcmp

end Selection
