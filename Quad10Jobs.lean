import Quad10Integer
import Quad10Spec
import Arc10All

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def quad10Mean (X A H : Cert8Box) := quad10Total X A
  (fun t => cert8BoxSub (cert8BoxL t) H) 16

def quad10Cut (X A P H K U : Cert8Box) := quad10Total X A
  (fun t => cert8BoxSub (arc10BoxJ P H K t) (arc10BoxJ P H K U)) 16

def quad10Pos (b : Cert8Box) : Prop := (cert8DenX : ℤ) < b.1*10^18
def quad10Neg (b : Cert8Box) : Prop := b.2*10^18 < -(cert8DenX:ℤ)

instance quad10PosDec (b : Cert8Box) : Decidable (quad10Pos b) := by
  unfold quad10Pos
  infer_instance

instance quad10NegDec (b : Cert8Box) : Decidable (quad10Neg b) := by
  unfold quad10Neg
  infer_instance

theorem quad10_pos {b : Cert8Box} {x : ℝ} (hx : Cert8In b x) (hp : quad10Pos b) :
    1/10^18 < x := by
  have hn : (cert8DenX:ℝ) < (b.1:ℝ)*10^18 := by
    exact_mod_cast (show (cert8DenX:ℤ) < b.1*10^18 from hp)
  apply lt_of_mul_lt_mul_right _ cert8_denpos.le
  linarith only [hx.1,hn]

theorem quad10_neg {b : Cert8Box} {x : ℝ} (hx : Cert8In b x) (hp : quad10Neg b) :
    x < -(1/10^18) := by
  have hn : (b.2:ℝ)*10^18 < -(cert8DenX:ℝ) := by
    exact_mod_cast (show b.2*10^18 < -(cert8DenX:ℤ) from hp)
  apply lt_of_mul_lt_mul_right _ cert8_denpos.le
  linarith only [hx.2,hn]

theorem quad10_score {x a h : ℝ} {X A H : Cert8Box}
    (hx : Cert8In X x) (ha : Cert8In A a) (hh : Cert8In H h)
    (hd : 0 ≤ x ∧ a ∈ Icc (-12:ℝ) 5 ∧ |h| ≤ 5) (hs : quad10Pos (quad10Mean X A H)) :
    0 < arc10I x (Quad10Ray a) (arc10Score h) := by
  have hi : Cert8In (quad10Mean X A H) (quad10Sum x a (arc10Score h)) :=
    quad10_in (G := fun t => cert8BoxSub (cert8BoxL t) H) hx ha (fun ht => ht.millsL.sub hh)
  linarith only [(abs_le.mp (quad10_ray (quad10_mean hd.2.2) hd.1 hd.2.1)).1,quad10_pos hi hs]

theorem quad10_cut {x a p h k u : ℝ} {X A P H K U : Cert8Box}
    (hx : Cert8In X x) (ha : Cert8In A a) (hp : Cert8In P p)
    (hh : Cert8In H h) (hk : Cert8In K k) (hu : Cert8In U u)
    (hd : 0 ≤ x ∧ a ∈ Icc (-12:ℝ) 5 ∧ a ≠ -12 ∧ |u| ≤ 5 ∧ |k| ≤ 200 ∧ |arc10B p h k| ≤ 200)
    (hs : quad10Neg (quad10Cut X A P H K U)) :
    arc10I x (Ioi a) (arc10Test p h k u) < 0 := by
  obtain ⟨he,hb,hn,hr,hk',hl⟩ := hd
  have hi : Cert8In (quad10Cut X A P H K U) (quad10Sum x a (arc10Test p h k u)) := by
    apply quad10_in (G := fun t => cert8BoxSub (arc10BoxJ P H K t) (arc10BoxJ P H K U)) hx ha
    intro t T ht
    rw [arc10_eval]
    exact (arc10_j hp hh hk ht).sub (arc10_j hp hh hk hu)
  have hj := quad10_ray (quad10_test hr hk' hl) he hb
  rw [Quad10Ray,if_neg hn] at hj
  linarith only [(abs_le.mp hj).2,quad10_neg hi hs]

theorem quad10_unit (t : ℤ) : Cert8In (arc10Unit t) ((t:ℝ)/1000) := by
  simpa [arc10Unit] using cert8_box_rat t 1000 (by decide)

theorem quad10_mean_all {x h : ℝ} {X H : Cert8Box} (hx : Cert8In X x) (hh : Cert8In H h)
    (hd : 0 ≤ x ∧ |h| ≤ 5)
    (hs : quad10Pos (quad10Mean X (arc10Unit (-12000)) H)) :
    0 < arc10I x univ (arc10Score h) := by
  have ha : Cert8In (arc10Unit (-12000)) (-12) := by convert quad10_unit (-12000) using 1;norm_num
  simpa only [Quad10Ray,if_pos rfl] using
    quad10_score hx ha hh ⟨hd.1,by norm_num,hd.2⟩ hs

theorem quad10_mean_cut {a h : ℝ} {A H : Cert8Box} (ha : Cert8In A a) (hh : Cert8In H h)
    (hd : 0 ≤ a ∧ a ≤ 5 ∧ |h| ≤ 5)
    (hs : quad10Pos (quad10Mean (arc10Unit 0) A H)) :
    0 < arc10I 0 (Ioi a) (arc10Score h) := by
  have hx : Cert8In (arc10Unit 0) 0 := by simpa using quad10_unit 0
  have he : a ≠ -12 := by linarith only [hd.1]
  simpa only [Quad10Ray,if_neg he] using
    quad10_score hx ha hh ⟨le_rfl,⟨by linarith only [hd.1],hd.2.1⟩,hd.2.2⟩ hs

end Selection
