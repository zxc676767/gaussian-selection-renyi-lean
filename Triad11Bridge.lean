import Triad11Monotone
import Triad11Secant

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open SharpGap

variable {ε : ℝ} {n : ℕ} {u v : Fin n → ℝ} {α a b c m : ℝ}

theorem triad11_bridge (hε : ε ∈ Ioc (0:ℝ) (1/10^5)) (hp : Law u) (hα : 1 < α)
    (hl : c < b) (hr : b < a) (hz : a+b+c = 3*m)
    (hs : 8*ε ≤ triad11Tau*(a-c)^2) (hu : a-c < 16/5)
    (h : ∀ t ∈ Ioo (c-m) (a-m),
      triad11WeightD ε t / triad11Weight ε t < sharp9H u v (α-1) (-(m+t))) :
    0 < divided (scorePower u v α) a b - divided (scorePower u v α) b c := by
  let F := scorePower u v α
  let Y := fun t => F (m+t)
  have hF : Differentiable ℝ F := fun t => ((gaussianJ_differentiable hp v t).hasDerivAt.rpow_const
    (p := α-1) (Or.inl (gaussianJ_pos hp v t).ne')).differentiableAt
  have hY : Differentiable ℝ Y := fun t => (tilt_translate hF m t).differentiableAt
  have hw (t) (ht : t ∈ Icc (c-m) (a-m)) : 0 < triad11Weight ε t := by
    have ht' : t ∈ Icc (-32/15:ℝ) (32/15) := by
      constructor <;> linarith only [hl,hr,hz,hu,ht.1,ht.2]
    linarith only [(triad11_weight hε ht').1.1]
  rw [← tilt_translate_divided hF m a b,← tilt_translate_divided hF m b c]
  exact triad11_secant hY (triad11_power_pos hp v hα m (b-m))
    (by linarith only [hz]) (by rw [show a-m-(c-m) = a-c by ring];exact hs) (sub_lt_sub_right hl m)
    (sub_lt_sub_right hr m) hw (triad11_monotone hp hα hw h)

theorem triad11_long_secant (hm : Sharp10Matched) (hε : ε ∈ Ioc (0:ℝ) (1/10^5))
    (hα : triadOrder-ε/100 ≤ α)
    (hp : Law u) (hn : (positiveSupport u).card = 3)
    {i j l : Fin n} (hi : 0 < u i) (hj : 0 < u j) (hl : 0 < u l)
    (h2 : v l < v j) (h1 : v j < v i) (hw : 8*ε ≤ triad11Tau*(v i-v l)^2) :
    0 < divided (scorePower u v α) (v i) (v j) - divided (scorePower u v α) (v j) (v l) := by
  have h3 := h2.trans h1
  have hij : i ≠ j := fun e => h1.ne (congrArg v e.symm)
  have hil : i ≠ l := fun e => h3.ne (congrArg v e.symm)
  have hjl : j ≠ l := fun e => h2.ne (congrArg v e.symm)
  have ha : 123/100 ≤ α := by
    linarith only [hα,hε.2,triad_interval.1]
  rcases le_or_gt (16/5) (v i-v l) with hside|hs
  · exact tri8_sides hp hn hi hj hl hij hjl h1.le h2.le ha (Or.inl hside)
  let m := (v i+v j+v l)/3
  have hz : v i+v j+v l = 3*m := by unfold m;ring
  have hs' : (∑ r ∈ positiveSupport u, v r) = ((3:ℕ):ℝ)*m := by
    rw [tri8_support hn hi hj hl hij hil hjl]
    simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,hij,hil,hjl,
      or_self,not_false_eq_true,Finset.sum_singleton]
    push_cast
    linarith only [hz]
  have hu (r) (hr : 0 < u r) : v r ≤ v i :=
    (tri8_range hn hi hj hl hij hjl h1.le h2.le h3 r hr).2
  apply triad11_bridge (v := v) hε hp (by linarith only [ha]) h2 h1 hz hw hs
  intro t ht
  obtain ⟨y,hy,he,hd⟩ := sharp9_match hp (by decide : 0 < 3) hn.symm hs' hu
    ⟨i,hi,by linarith only [hz,h3,h1]⟩ ⟨l,hl,h3⟩ (-(m+t))
  exact triad11_pressure hm hε hα hp
    ⟨by linarith only [ht.1,hz,h1,hs],by linarith only [ht.2,hz,h2,hs]⟩
    (by linarith only [hy.1]) (by linarith only [hy.2,ht.1,hs]) he hd

end Selection
