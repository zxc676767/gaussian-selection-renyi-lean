import Triad12Window
import Triad12Sample01
import Triad12Sample02
import Triad12Sample03
import Triad12Sample04
import Triad12Sample05
import Triad12Sample06
import Triad12Sample07
import Triad12Sample08
import Triad12Sample09
import Triad12Sample10
import Triad12Sample11
import Triad12Sample12
import Triad12Sample13
import Triad12Sample14
import Triad12Sample15
import Triad12Sample16
import Triad12Sample17
import Triad12Sample18
import Triad12Sample19
import Triad12Sample20
import Triad12Sample21
import Triad12Sample22
import Triad12Sample23
import Triad12Sample24
import Triad12Sample25
import Triad12Sample26
import Triad12Sample27
import Triad12Sample28
import Triad12Sample29
import Triad12Sample30

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

set_option maxHeartbeats 2200000 in
theorem triad12_closed : Triad12Full := by
  have h1 := triad12_node_01.read.span (by norm_num)
  have h2 := h1.join (triad12_node_02.read.span (by norm_num))
  have h3 := h2.join (triad12_node_03.read.span (by norm_num))
  have h4 := h3.join (triad12_node_04.read.span (by norm_num))
  have h5 := h4.join (triad12_node_05.read.span (by norm_num))
  have h6 := h5.join (triad12_node_06.read.span (by norm_num))
  have h7 := h6.join (triad12_node_07.read.span (by norm_num))
  have h8 := h7.join (triad12_node_08.read.span (by norm_num))
  have h9 := h8.join (triad12_node_09.read.span (by norm_num))
  have h10 := h9.join (triad12_node_10.read.span (by norm_num))
  have h11 := h10.join (triad12_node_11.read.span (by norm_num))
  have h12 := h11.join (triad12_node_12.read.span (by norm_num))
  have h13 := h12.join (triad12_node_13.read.span (by norm_num))
  have h14 := h13.join (triad12_node_14.read.span (by norm_num))
  have h15 := h14.join (triad12_node_15.read.span (by norm_num))
  have h16 := h15.join (triad12_node_16.read.span (by norm_num))
  have h17 := h16.join (triad12_node_17.read.span (by norm_num))
  have h18 := h17.join (triad12_node_18.read.span (by norm_num))
  have h19 := h18.join (triad12_node_19.read.span (by norm_num))
  have h20 := h19.join (triad12_node_20.read.span (by norm_num))
  have h21 := h20.join (triad12_node_21.read.span (by norm_num))
  have h22 := h21.join (triad12_node_22.read.span (by norm_num))
  have h23 := h22.join (triad12_node_23.read.span (by norm_num))
  have h24 := h23.join (triad12_node_24.read.span (by norm_num))
  have h25 := h24.join (triad12_node_25.read.span (by norm_num))
  have h26 := h25.join (triad12_node_26.read.span (by norm_num))
  have h27 := h26.join (triad12_node_27.read.span (by norm_num))
  have h28 := h27.join (triad12_node_28.read.span (by norm_num))
  have h29 := h28.join (triad12_node_29.read.span (by norm_num))
  have h30 := h29.join (triad12_node_30.read.span (by norm_num))
  exact h30

end Selection
