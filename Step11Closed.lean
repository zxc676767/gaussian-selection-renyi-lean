import Step11Bridge
import Step11Group01
import Step11Group02
import Step11Group03
import Step11Group04
import Step11Group05
import Step11Group06
import Step11Group07
import Step11Group08
import Step11Group09
import Step11Group10
import Step11Group11
import Step11Group12
import Step11Group13
import Step11Group14
import Step11Group15
import Step11Group16
import Step11Group17
import Step11Group18
import Step11Group19
import Step11Group20
import Step11Group21
import Step11Group22
import Step11Group23
import Step11Group24
import Step11Group25
import Step11Group26
import Step11Group27
import Step11Group28
import Step11Group29
import Step11Group30
import Step11Group31
import Step11Group32
import Step11Group33
import Step11Group34
import Step11Group35
import Step11Group36
import Step11Group37
import Step11Group38
import Step11Group39
import Step11Group40
import Step11Group41
import Step11Group42
import Step11Group43
import Step11Group44
import Step11Group45
import Step11Group46
import Step11Group47
import Step11Group48
import Step11Group49
import Step11Group50
import Step11Group51
import Step11Group52
import Step11Group53

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048

open SharpGap

theorem sharp10_matches : Sharp10Matched := by
  intro i hi
  interval_cases i
  · exact step11_block_eq (u := step11Inputs01) (r := step11Values01) step11_block_01
  · exact step11_block_eq (u := step11Inputs02) (r := step11Values02) step11_block_02
  · exact step11_block_eq (u := step11Inputs03) (r := step11Values03) step11_block_03
  · exact step11_block_eq (u := step11Inputs04) (r := step11Values04) step11_block_04
  · exact step11_block_eq (u := step11Inputs05) (r := step11Values05) step11_block_05
  · exact step11_block_eq (u := step11Inputs06) (r := step11Values06) step11_block_06
  · exact step11_block_eq (u := step11Inputs07) (r := step11Values07) step11_block_07
  · exact step11_block_eq (u := step11Inputs08) (r := step11Values08) step11_block_08
  · exact step11_block_eq (u := step11Inputs09) (r := step11Values09) step11_block_09
  · exact step11_block_eq (u := step11Inputs10) (r := step11Values10) step11_block_10
  · exact step11_block_eq (u := step11Inputs11) (r := step11Values11) step11_block_11
  · exact step11_block_eq (u := step11Inputs12) (r := step11Values12) step11_block_12
  · exact step11_block_eq (u := step11Inputs13) (r := step11Values13) step11_block_13
  · exact step11_block_eq (u := step11Inputs14) (r := step11Values14) step11_block_14
  · exact step11_block_eq (u := step11Inputs15) (r := step11Values15) step11_block_15
  · exact step11_block_eq (u := step11Inputs16) (r := step11Values16) step11_block_16
  · exact step11_block_eq (u := step11Inputs17) (r := step11Values17) step11_block_17
  · exact step11_block_eq (u := step11Inputs18) (r := step11Values18) step11_block_18
  · exact step11_block_eq (u := step11Inputs19) (r := step11Values19) step11_block_19
  · exact step11_block_eq (u := step11Inputs20) (r := step11Values20) step11_block_20
  · exact step11_block_eq (u := step11Inputs21) (r := step11Values21) step11_block_21
  · exact step11_block_eq (u := step11Inputs22) (r := step11Values22) step11_block_22
  · exact step11_block_eq (u := step11Inputs23) (r := step11Values23) step11_block_23
  · exact step11_block_eq (u := step11Inputs24) (r := step11Values24) step11_block_24
  · exact step11_block_eq (u := step11Inputs25) (r := step11Values25) step11_block_25
  · exact step11_block_eq (u := step11Inputs26) (r := step11Values26) step11_block_26
  · exact step11_block_eq (u := step11Inputs27) (r := step11Values27) step11_block_27
  · exact step11_block_eq (u := step11Inputs28) (r := step11Values28) step11_block_28
  · exact step11_block_eq (u := step11Inputs29) (r := step11Values29) step11_block_29
  · exact step11_block_eq (u := step11Inputs30) (r := step11Values30) step11_block_30
  · exact step11_block_eq (u := step11Inputs31) (r := step11Values31) step11_block_31
  · exact step11_block_eq (u := step11Inputs32) (r := step11Values32) step11_block_32
  · exact step11_block_eq (u := step11Inputs33) (r := step11Values33) step11_block_33
  · exact step11_block_eq (u := step11Inputs34) (r := step11Values34) step11_block_34
  · exact step11_block_eq (u := step11Inputs35) (r := step11Values35) step11_block_35
  · exact step11_block_eq (u := step11Inputs36) (r := step11Values36) step11_block_36
  · exact step11_block_eq (u := step11Inputs37) (r := step11Values37) step11_block_37
  · exact step11_block_eq (u := step11Inputs38) (r := step11Values38) step11_block_38
  · exact step11_block_eq (u := step11Inputs39) (r := step11Values39) step11_block_39
  · exact step11_block_eq (u := step11Inputs40) (r := step11Values40) step11_block_40
  · exact step11_block_eq (u := step11Inputs41) (r := step11Values41) step11_block_41
  · exact step11_block_eq (u := step11Inputs42) (r := step11Values42) step11_block_42
  · exact step11_block_eq (u := step11Inputs43) (r := step11Values43) step11_block_43
  · exact step11_block_eq (u := step11Inputs44) (r := step11Values44) step11_block_44
  · exact step11_block_eq (u := step11Inputs45) (r := step11Values45) step11_block_45
  · exact step11_block_eq (u := step11Inputs46) (r := step11Values46) step11_block_46
  · exact step11_block_eq (u := step11Inputs47) (r := step11Values47) step11_block_47
  · exact step11_block_eq (u := step11Inputs48) (r := step11Values48) step11_block_48
  · exact step11_block_eq (u := step11Inputs49) (r := step11Values49) step11_block_49
  · exact step11_block_eq (u := step11Inputs50) (r := step11Values50) step11_block_50
  · exact step11_block_eq (u := step11Inputs51) (r := step11Values51) step11_block_51
  · exact step11_block_eq (u := step11Inputs52) (r := step11Values52) step11_block_52
  · exact step11_block_eq (u := step11Inputs53) (r := step11Values53) step11_block_53

theorem sharp10_closed_uniform {x : ℝ} (ht : x ∈ Set.Icc (-2.35:ℝ) (32/15)) :
    x^2/10^16 ≤ sharp10F x :=
  sharp10_match_uniform sharp10_matches ht

theorem sharp10_closed_center : Sharp9Center :=
  sharp10_match_center sharp10_matches

theorem sharp10_closed : RankThree triadOrder :=
  sharp10_match_rank sharp10_matches

theorem sharp10_closed_iff {α : ℝ} (ha : 1 < α) : RankThree α ↔ triadOrder ≤ α :=
  sharp10_match_iff sharp10_matches ha

end Selection
