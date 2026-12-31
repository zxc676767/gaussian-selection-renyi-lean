import Orbit11Penalty
import Orbit11Param

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {j k l m n : ℕ} {vertex : Bool} {a b : ℝ}

theorem orbit11_parA_above (ha : 1 < a) (hab : a ≤ b) (q : Orbit11Cube)
    (_hq : q ∈ orbit11Box 0) : 1 < orbit11ParA a b q :=
  ha.trans_le (orbit11_between hab q.1).1

theorem orbit11_main_cont (B : Orbit11Band (1+l+1) j vertex) (ha : 1 < a) (hab : a ≤ b) :
    ContinuousOn (fun q => orbit11Track 1 l 1 (orbit11ParA a b q) (orbit11ParH j vertex q)
      (orbit11ParU q)) (orbit11Box 0) := by
  have P : Orbit11Param (orbit11Box 0) 1 l 1 (orbit11ParA a b) (orbit11ParH j vertex)
      orbit11ParU := by
    refine ⟨by decide,by decide,(orbit11_parA a b).continuousOn,orbit11_parH B,
      (continuous_snd.comp continuous_snd).continuousOn,orbit11_parA_above ha hab,?_,?_,?_⟩
    · intro q hq
      simpa only [orbit11ParH,Nat.cast_one,log_one] using (B.level (orbit11_box_coords.mp hq).2.1).1
    · intro q hq
      simpa only [orbit11ParH,Nat.cast_add,Nat.cast_one] using (B.level (orbit11_box_coords.mp hq).2.1).2
    exact fun _ hq => (orbit11_box_coords.mp hq).2.2
  exact P.track

theorem orbit11_rival_cont (B : Orbit11Band n j vertex) (ha : 1 < a) (hab : a ≤ b)
    (S : Orbit11Strip false n k 0 m (orbit11BandLevel j vertex (1/2))) :
    ContinuousOn (fun q => orbit11Track k 0 m (orbit11ParA a b q) (orbit11ParH j vertex q)
      (1/2)) (orbit11Box 0) := by
  by_cases hm : m = 0
  · simp only [orbit11Track,hm,if_true]
    exact continuousOn_const
  have H (q : Orbit11Cube) (hq : q ∈ orbit11Box 0) :
      log k < orbit11ParH j vertex q ∧
      orbit11ParH j vertex q < log ((k:ℝ)+(↑(0 : ℕ))+m) := by
    have T := B.stable (by norm_num : (1:ℝ)/2 ∈ Ioo 0 1) (orbit11_box_coords.mp hq).2.1 S
    rcases T.2.2 with ⟨e,_⟩|⟨_,lo,hi,_⟩
    · exact (hm e).elim
    exact ⟨lo,hi⟩
  have P : Orbit11Param (orbit11Box 0) k 0 m (orbit11ParA a b) (orbit11ParH j vertex)
      (fun _ => 1/2) :=
    ⟨S.2.1,Nat.pos_of_ne_zero hm,(orbit11_parA a b).continuousOn,orbit11_parH B,
      continuousOn_const,orbit11_parA_above ha hab,fun q hq => (H q hq).1,
      fun q hq => (H q hq).2,fun _ _ => by norm_num⟩
  exact P.track

theorem orbit11_penalty_cont (B : Orbit11Band (1+l+1) j vertex) (ha : 1 < a) (hab : a ≤ b)
    (k m : ℕ) :
    ContinuousOn (orbit11Penalty l j vertex a b k m) (orbit11Box 0) := by
  unfold orbit11Penalty
  by_cases h : Orbit11Strip false (1+l+1) k 0 m (orbit11BandLevel j vertex (1/2))
  · simp only [if_pos h]
    have hf : Continuous (fun x : ℝ => max 0 x) := continuous_const.max continuous_id
    exact hf.comp_continuousOn ((orbit11_main_cont B ha hab).sub (orbit11_rival_cont B ha hab h))
  simp only [if_neg h]
  exact continuousOn_const

theorem orbit11_excess_cont (B : Orbit11Band (1+l+1) j vertex) (ha : 1 < a) (hab : a ≤ b) :
    ContinuousOn (orbit11Excess l j vertex a b) (orbit11Box 0) := by
  unfold orbit11Excess
  exact continuousOn_finset_sum _ (fun k _ =>
    continuousOn_finset_sum _ (fun m _ => orbit11_penalty_cont B ha hab k m))

theorem orbit11_cell_iff (B : Orbit11Band (1+l+1) j vertex) (hl : 0 < l)
    (ha : 1 < a) (hab : a ≤ b) :
    0 < orbit11Cell l j vertex a b ↔
      ∃ x ∈ Ioo (0:ℝ) 1, ∃ y ∈ Ioo (0:ℝ) 1,
        Orbit11Competition l (orbit11Between a b x) (orbit11BandLevel j vertex y) := by
  rw [orbit11Cell,orbit11_box_test (orbit11_excess_cont B ha hab)]
  constructor
  · rintro ⟨q,hq,he⟩
    obtain ⟨hx,hy,hu⟩ := orbit11_box_coords.mp hq
    exact ⟨q.1,hx,q.2.1,hy,hl,B.level hy,q.2.2,hu,(orbit11_excess_iff B hq).mp he⟩
  rintro ⟨x,hx,y,hy,_,_,u,hu,hb⟩
  have hq : (x,y,u) ∈ orbit11Box 0 := orbit11_box_coords.mpr ⟨hx,hy,hu⟩
  exact ⟨_,hq,(orbit11_excess_iff B hq).mpr hb⟩

end Selection
