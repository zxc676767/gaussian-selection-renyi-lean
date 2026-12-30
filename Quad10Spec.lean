import Quad10Form
import Arc10Row

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem quad10_mean {h : ℝ} (hh : |h| ≤ 5) : Quad10Fit (arc10Score h) := by
  refine ⟨-h,1,0,0,?_,by rw [abs_neg]; exact hh.trans (by norm_num),by norm_num,by norm_num,by norm_num⟩
  ext t
  unfold arc10Score quad10F
  ring

theorem quad10_test {p h A u : ℝ} (hu : |u| ≤ 5)
    (ha : |A| ≤ 200) (hb : |arc10B p h A| ≤ 200) : Quad10Fit (arc10Test p h A u) := by
  have hd : |(-A)| ≤ 200 := by rwa [abs_neg]
  have hm := quad10_near (r := 6) (by norm_num) (t := u) (by linarith only [hu])
    (by norm_num : |(0:ℝ)| ≤ 200) hb hd (by norm_num : |(1:ℝ)| ≤ 200)
  refine ⟨-arc10C p h A-arc10J p h A u,arc10B p h A,-A,1,?_,?_,
    hb.trans (by norm_num),hd.trans (by norm_num),by norm_num⟩
  · ext t
    simp only [arc10Test,quad10F,osc9F,one_mul]
  have he : -arc10C p h A-arc10J p h A u = -quad10F 0 (arc10B p h A) (-A) 1 u := by
    unfold arc10J quad10F osc9F
    ring
  rw [he,abs_neg]
  exact hm.trans (by norm_num)

end Selection
