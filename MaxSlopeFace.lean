import MaxSlopeBound

/-! The slope test on the relative interior of an arbitrary face.
Only the two opening coordinates require a calibration equation. -/
noncomputable section
open scoped Topology
open Real Filter
namespace Selection

theorem max_face_slope_lower {n : ℕ} {p c : Fin n → ℝ} {α h : ℝ} {i j : Fin n} (hs : PriceSolution α h p c) (hj : 0 < p j)
    {L : ℝ} (hl : L < deriv (gaussianJ p c) (c j)) :
    ∀ᶠ z : (Fin n → ℝ) × (Fin n → ℝ) in 𝓝 (p,c),
      z.1 i = gaussianJ p z.2 (z.2 i) → z.1 j = gaussianJ p z.2 (z.2 j) → z.1 j < z.1 i →
        z.2 j < z.2 i ∧ L*(z.2 i-z.2 j) < z.1 i-z.1 j := by
  obtain ⟨a,b,hax,hab,he⟩ := max_slope_left hs.law c hl
  rw [← hs.mass j hj] at he
  let F := 𝓝 (p,c)
  have hu (l : Fin n) : Tendsto (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.1 l) F (𝓝 (p l)) :=
    ((continuous_apply l).comp continuous_fst).continuousAt
  have hv (l : Fin n) : Tendsto (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.2 l) F (𝓝 (c l)) :=
    ((continuous_apply l).comp continuous_snd).continuousAt
  have hbound : ∀ᶠ z : (Fin n → ℝ) × (Fin n → ℝ) in F, ∀ l, c l-z.2 l < b-a := by
    apply Filter.eventually_all.mpr
    intro l
    exact (tendsto_const_nhds.sub (hv l)).eventually
      (gt_mem_nhds (show c l-c l < b-a by linarith only [hab]))
  have hw := (hu j).sub ((hv j).const_mul L)
  filter_upwards [hbound,(hv j).eventually (lt_mem_nhds hax),hw.eventually (lt_mem_nhds he)]
    with z hz hzj hz'
  intro hmi hmj hji
  have hji' : z.2 j < z.2 i := by
    apply (gaussianJ_strictMono hs.law z.2).lt_iff_lt.mp
    rwa [← hmj,← hmi]
  refine ⟨hji',?_⟩
  rw [hmi,hmj]
  apply max_slope_chord hs.law _ hzj hji'
  rw [← hmj]
  exact (sub_le_sub (max_slope_shift hs.law hz) le_rfl).trans_lt hz'

theorem max_face_slope_bound {n : ℕ} [NeZero n] {p c : Fin n → ℝ} {α h T η : ℝ}
    {i j k : Fin n} (hs : PriceSolution α h p c) (ha : 1 < α)
    (hi : 0 < p i)
    (hf : AffinePricing (gaussianJ p c) p c (α-1) T η)
    (he : p i = p j) (hk : p i < p k)
    (hbad : 1 < T*((α-1)*(p i)^(α-1-1)*deriv (gaussianJ p c) (c i))) :
    ∀ᶠ z : (Fin n → ℝ) × (Fin n → ℝ) in 𝓝 (p,c),
      let u := z.1
      let v := z.2
      (∀ l, 0 < p l → u l = gaussianJ p v (v l)) → u j < u i →
        (v i-v j)*((u k)^(α-1)-(u i)^(α-1)) < (v k-v i)*((u i)^(α-1)-(u j)^(α-1)) := by
  let β := α-1
  have hb : 0 < β := sub_pos.mpr ha
  have hj := hi.trans_eq he
  have hk' := hi.trans hk
  have hci : c i = c j := by
    rw [(hf.price i hi).2.2,(hf.price j hj).2.2,he]
  have hki := hs.ordered ha hi hk
  obtain ⟨L,D,_,hL,hD,hd,hl⟩ :=
    max_slope_room (mul_pos hb (rpow_pos_of_pos hi (β-1))) hf.mult hbad
  rw [hci] at hL
  obtain ⟨a,b,hx,hpower⟩ := max_slope_power hi hd
  have hxa : a < p j := he ▸ hx.1
  have hc : c k-c i = T*((p k)^β-(p i)^β) := by
    rw [(hf.price k hk').2.2,(hf.price i hi).2.2]
    unfold β
    ring
  have hg : (p k)^β-(p i)^β < (c k-c i)*(D*L) := by
    rw [hc]
    have hh := sub_pos.mpr (rpow_lt_rpow hi.le hk hb)
    linarith only [mul_lt_mul_of_pos_left hl hh]
  let F := 𝓝 (p,c)
  have hu (l : Fin n) : Tendsto (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.1 l) F (𝓝 (p l)) :=
    ((continuous_apply l).comp continuous_fst).continuousAt
  have hv (l : Fin n) : Tendsto (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.2 l) F (𝓝 (c l)) :=
    ((continuous_apply l).comp continuous_snd).continuousAt
  have hr (l : Fin n) (hl : 0 < p l) :
      Tendsto (fun z : (Fin n → ℝ) × (Fin n → ℝ) => (z.1 l)^β) F (𝓝 ((p l)^β)) :=
    ((hasDerivAt_rpow_const (p := β) (Or.inl hl.ne')).continuousAt.tendsto).comp (hu l)
  have hcomp := ((hr k hk').sub (hr i hi)).eventually_lt (((hv k).sub (hv i)).mul_const (D*L)) hg
  filter_upwards [max_face_slope_lower (i := i) hs hj hL,hcomp,
    (hu j).eventually (lt_mem_nhds hxa),(hu i).eventually (gt_mem_nhds hx.2),
    (hv i).eventually_lt (hv k) hki] with z hch hcmp hzj hzi hzk
  change (∀ l, 0 < p l → z.1 l = gaussianJ p z.2 (z.2 l)) → z.1 j < z.1 i →
    (z.2 i-z.2 j)*((z.1 k)^β-(z.1 i)^β) < (z.2 k-z.2 i)*((z.1 i)^β-(z.1 j)^β)
  intro hu' hji
  obtain ⟨hv',hl'⟩ := hch (hu' i hi) (hu' j hj) hji
  exact max_slope_cross (sub_pos.mpr hv') (sub_pos.mpr hzk) hD hl'
    (hpower (z.1 j) (z.1 i) hzj hji hzi) hcmp

end Selection
