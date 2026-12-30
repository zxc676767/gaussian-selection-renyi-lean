import Sharp10Scalars
import Sharp10Reduced

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048

open SharpGap

/- The only remaining premises identify candidate data with canonical panel sums. -/
def sharp10Match : ℕ → Prop
  | 0 => sharp10BlockSum sharp10Inputs01 55 = sharp10Values01
  | 1 => sharp10BlockSum sharp10Inputs02 55 = sharp10Values02
  | 2 => sharp10BlockSum sharp10Inputs03 55 = sharp10Values03
  | 3 => sharp10BlockSum sharp10Inputs04 55 = sharp10Values04
  | 4 => sharp10BlockSum sharp10Inputs05 55 = sharp10Values05
  | 5 => sharp10BlockSum sharp10Inputs06 55 = sharp10Values06
  | 6 => sharp10BlockSum sharp10Inputs07 55 = sharp10Values07
  | 7 => sharp10BlockSum sharp10Inputs08 55 = sharp10Values08
  | 8 => sharp10BlockSum sharp10Inputs09 55 = sharp10Values09
  | 9 => sharp10BlockSum sharp10Inputs10 55 = sharp10Values10
  | 10 => sharp10BlockSum sharp10Inputs11 55 = sharp10Values11
  | 11 => sharp10BlockSum sharp10Inputs12 55 = sharp10Values12
  | 12 => sharp10BlockSum sharp10Inputs13 55 = sharp10Values13
  | 13 => sharp10BlockSum sharp10Inputs14 55 = sharp10Values14
  | 14 => sharp10BlockSum sharp10Inputs15 55 = sharp10Values15
  | 15 => sharp10BlockSum sharp10Inputs16 55 = sharp10Values16
  | 16 => sharp10BlockSum sharp10Inputs17 55 = sharp10Values17
  | 17 => sharp10BlockSum sharp10Inputs18 55 = sharp10Values18
  | 18 => sharp10BlockSum sharp10Inputs19 55 = sharp10Values19
  | 19 => sharp10BlockSum sharp10Inputs20 55 = sharp10Values20
  | 20 => sharp10BlockSum sharp10Inputs21 55 = sharp10Values21
  | 21 => sharp10BlockSum sharp10Inputs22 55 = sharp10Values22
  | 22 => sharp10BlockSum sharp10Inputs23 55 = sharp10Values23
  | 23 => sharp10BlockSum sharp10Inputs24 55 = sharp10Values24
  | 24 => sharp10BlockSum sharp10Inputs25 55 = sharp10Values25
  | 25 => sharp10BlockSum sharp10Inputs26 55 = sharp10Values26
  | 26 => sharp10BlockSum sharp10Inputs27 55 = sharp10Values27
  | 27 => sharp10BlockSum sharp10Inputs28 55 = sharp10Values28
  | 28 => sharp10BlockSum sharp10Inputs29 55 = sharp10Values29
  | 29 => sharp10BlockSum sharp10Inputs30 55 = sharp10Values30
  | 30 => sharp10BlockSum sharp10Inputs31 55 = sharp10Values31
  | 31 => sharp10BlockSum sharp10Inputs32 55 = sharp10Values32
  | 32 => sharp10BlockSum sharp10Inputs33 55 = sharp10Values33
  | 33 => sharp10BlockSum sharp10Inputs34 55 = sharp10Values34
  | 34 => sharp10BlockSum sharp10Inputs35 55 = sharp10Values35
  | 35 => sharp10BlockSum sharp10Inputs36 55 = sharp10Values36
  | 36 => sharp10BlockSum sharp10Inputs37 55 = sharp10Values37
  | 37 => sharp10BlockSum sharp10Inputs38 55 = sharp10Values38
  | 38 => sharp10BlockSum sharp10Inputs39 55 = sharp10Values39
  | 39 => sharp10BlockSum sharp10Inputs40 55 = sharp10Values40
  | 40 => sharp10BlockSum sharp10Inputs41 55 = sharp10Values41
  | 41 => sharp10BlockSum sharp10Inputs42 55 = sharp10Values42
  | 42 => sharp10BlockSum sharp10Inputs43 55 = sharp10Values43
  | 43 => sharp10BlockSum sharp10Inputs44 55 = sharp10Values44
  | 44 => sharp10BlockSum sharp10Inputs45 55 = sharp10Values45
  | 45 => sharp10BlockSum sharp10Inputs46 55 = sharp10Values46
  | 46 => sharp10BlockSum sharp10Inputs47 55 = sharp10Values47
  | 47 => sharp10BlockSum sharp10Inputs48 55 = sharp10Values48
  | 48 => sharp10BlockSum sharp10Inputs49 55 = sharp10Values49
  | 49 => sharp10BlockSum sharp10Inputs50 55 = sharp10Values50
  | 50 => sharp10BlockSum sharp10Inputs51 55 = sharp10Values51
  | 51 => sharp10BlockSum sharp10Inputs52 55 = sharp10Values52
  | 52 => sharp10BlockSum sharp10Inputs53 55 = sharp10Values53
  | _ => sharp10BlockSum sharp10Inputs00 55 = sharp10Values00

def Sharp10Matched : Prop := ∀ i < 53, sharp10Match i

theorem sharp10_join_R (h : Sharp10Matched) (i : Fin 65) :
    Sharp10Check (sharp10Ri (i.val+29)) (sharp10Ri (i.val+30)) := by
  have h01 : sharp10BlockSum sharp10Inputs01 55 = sharp10Values01 := h 0 (by decide)
  have h02 : sharp10BlockSum sharp10Inputs02 55 = sharp10Values02 := h 1 (by decide)
  have h03 : sharp10BlockSum sharp10Inputs03 55 = sharp10Values03 := h 2 (by decide)
  have h04 : sharp10BlockSum sharp10Inputs04 55 = sharp10Values04 := h 3 (by decide)
  have h05 : sharp10BlockSum sharp10Inputs05 55 = sharp10Values05 := h 4 (by decide)
  have h06 : sharp10BlockSum sharp10Inputs06 55 = sharp10Values06 := h 5 (by decide)
  have h07 : sharp10BlockSum sharp10Inputs07 55 = sharp10Values07 := h 6 (by decide)
  have h08 : sharp10BlockSum sharp10Inputs08 55 = sharp10Values08 := h 7 (by decide)
  have h09 : sharp10BlockSum sharp10Inputs09 55 = sharp10Values09 := h 8 (by decide)
  have h10 : sharp10BlockSum sharp10Inputs10 55 = sharp10Values10 := h 9 (by decide)
  have h11 : sharp10BlockSum sharp10Inputs11 55 = sharp10Values11 := h 10 (by decide)
  have h12 : sharp10BlockSum sharp10Inputs12 55 = sharp10Values12 := h 11 (by decide)
  have h13 : sharp10BlockSum sharp10Inputs13 55 = sharp10Values13 := h 12 (by decide)
  have h14 : sharp10BlockSum sharp10Inputs14 55 = sharp10Values14 := h 13 (by decide)
  have h15 : sharp10BlockSum sharp10Inputs15 55 = sharp10Values15 := h 14 (by decide)
  have h16 : sharp10BlockSum sharp10Inputs16 55 = sharp10Values16 := h 15 (by decide)
  have h17 : sharp10BlockSum sharp10Inputs17 55 = sharp10Values17 := h 16 (by decide)
  obtain ⟨i,hi⟩ := i
  interval_cases i
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h01).1 (sharp10_block_parts h01).2.1
      sharp10_scalar_R_29
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h01).2.1 (sharp10_block_parts h01).2.2.1
      sharp10_scalar_R_30
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h01).2.2.1 (sharp10_block_parts h01).2.2.2
      sharp10_scalar_R_31
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h01).2.2.2 (sharp10_block_parts h02).1
      sharp10_scalar_R_32
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h02).1 (sharp10_block_parts h02).2.1
      sharp10_scalar_R_33
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h02).2.1 (sharp10_block_parts h02).2.2.1
      sharp10_scalar_R_34
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h02).2.2.1 (sharp10_block_parts h02).2.2.2
      sharp10_scalar_R_35
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h02).2.2.2 (sharp10_block_parts h03).1
      sharp10_scalar_R_36
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h03).1 (sharp10_block_parts h03).2.1
      sharp10_scalar_R_37
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h03).2.1 (sharp10_block_parts h03).2.2.1
      sharp10_scalar_R_38
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h03).2.2.1 (sharp10_block_parts h03).2.2.2
      sharp10_scalar_R_39
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h03).2.2.2 (sharp10_block_parts h04).1
      sharp10_scalar_R_40
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h04).1 (sharp10_block_parts h04).2.1
      sharp10_scalar_R_41
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h04).2.1 (sharp10_block_parts h04).2.2.1
      sharp10_scalar_R_42
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h04).2.2.1 (sharp10_block_parts h04).2.2.2
      sharp10_scalar_R_43
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h04).2.2.2 (sharp10_block_parts h05).1
      sharp10_scalar_R_44
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h05).1 (sharp10_block_parts h05).2.1
      sharp10_scalar_R_45
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h05).2.1 (sharp10_block_parts h05).2.2.1
      sharp10_scalar_R_46
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h05).2.2.1 (sharp10_block_parts h05).2.2.2
      sharp10_scalar_R_47
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h05).2.2.2 (sharp10_block_parts h06).1
      sharp10_scalar_R_48
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h06).1 (sharp10_block_parts h06).2.1
      sharp10_scalar_R_49
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h06).2.1 (sharp10_block_parts h06).2.2.1
      sharp10_scalar_R_50
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h06).2.2.1 (sharp10_block_parts h06).2.2.2
      sharp10_scalar_R_51
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h06).2.2.2 (sharp10_block_parts h07).1
      sharp10_scalar_R_52
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h07).1 (sharp10_block_parts h07).2.1
      sharp10_scalar_R_53
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h07).2.1 (sharp10_block_parts h07).2.2.1
      sharp10_scalar_R_54
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h07).2.2.1 (sharp10_block_parts h07).2.2.2
      sharp10_scalar_R_55
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h07).2.2.2 (sharp10_block_parts h08).1
      sharp10_scalar_R_56
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h08).1 (sharp10_block_parts h08).2.1
      sharp10_scalar_R_57
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h08).2.1 (sharp10_block_parts h08).2.2.1
      sharp10_scalar_R_58
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h08).2.2.1 (sharp10_block_parts h08).2.2.2
      sharp10_scalar_R_59
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h08).2.2.2 (sharp10_block_parts h09).1
      sharp10_scalar_R_60
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h09).1 (sharp10_block_parts h09).2.1
      sharp10_scalar_R_61
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h09).2.1 (sharp10_block_parts h09).2.2.1
      sharp10_scalar_R_62
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h09).2.2.1 (sharp10_block_parts h09).2.2.2
      sharp10_scalar_R_63
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h09).2.2.2 (sharp10_block_parts h10).1
      sharp10_scalar_R_64
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h10).1 (sharp10_block_parts h10).2.1
      sharp10_scalar_R_65
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h10).2.1 (sharp10_block_parts h10).2.2.1
      sharp10_scalar_R_66
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h10).2.2.1 (sharp10_block_parts h10).2.2.2
      sharp10_scalar_R_67
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h10).2.2.2 (sharp10_block_parts h11).1
      sharp10_scalar_R_68
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h11).1 (sharp10_block_parts h11).2.1
      sharp10_scalar_R_69
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h11).2.1 (sharp10_block_parts h11).2.2.1
      sharp10_scalar_R_70
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h11).2.2.1 (sharp10_block_parts h11).2.2.2
      sharp10_scalar_R_71
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h11).2.2.2 (sharp10_block_parts h12).1
      sharp10_scalar_R_72
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h12).1 (sharp10_block_parts h12).2.1
      sharp10_scalar_R_73
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h12).2.1 (sharp10_block_parts h12).2.2.1
      sharp10_scalar_R_74
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h12).2.2.1 (sharp10_block_parts h12).2.2.2
      sharp10_scalar_R_75
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h12).2.2.2 (sharp10_block_parts h13).1
      sharp10_scalar_R_76
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h13).1 (sharp10_block_parts h13).2.1
      sharp10_scalar_R_77
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h13).2.1 (sharp10_block_parts h13).2.2.1
      sharp10_scalar_R_78
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h13).2.2.1 (sharp10_block_parts h13).2.2.2
      sharp10_scalar_R_79
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h13).2.2.2 (sharp10_block_parts h14).1
      sharp10_scalar_R_80
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h14).1 (sharp10_block_parts h14).2.1
      sharp10_scalar_R_81
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h14).2.1 (sharp10_block_parts h14).2.2.1
      sharp10_scalar_R_82
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h14).2.2.1 (sharp10_block_parts h14).2.2.2
      sharp10_scalar_R_83
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h14).2.2.2 (sharp10_block_parts h15).1
      sharp10_scalar_R_84
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h15).1 (sharp10_block_parts h15).2.1
      sharp10_scalar_R_85
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h15).2.1 (sharp10_block_parts h15).2.2.1
      sharp10_scalar_R_86
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h15).2.2.1 (sharp10_block_parts h15).2.2.2
      sharp10_scalar_R_87
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h15).2.2.2 (sharp10_block_parts h16).1
      sharp10_scalar_R_88
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h16).1 (sharp10_block_parts h16).2.1
      sharp10_scalar_R_89
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h16).2.1 (sharp10_block_parts h16).2.2.1
      sharp10_scalar_R_90
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h16).2.2.1 (sharp10_block_parts h16).2.2.2
      sharp10_scalar_R_91
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h16).2.2.2 (sharp10_block_parts h17).1
      sharp10_scalar_R_92
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h17).1 (sharp10_block_parts h17).2.1
      sharp10_scalar_R_93

theorem sharp10_join_L (h : Sharp10Matched) (i : Fin 54) :
    Sharp10Check (sharp10Li (i.val+37)) (sharp10Li (i.val+36)) := by
  have h17 : sharp10BlockSum sharp10Inputs17 55 = sharp10Values17 := h 16 (by decide)
  have h18 : sharp10BlockSum sharp10Inputs18 55 = sharp10Values18 := h 17 (by decide)
  have h19 : sharp10BlockSum sharp10Inputs19 55 = sharp10Values19 := h 18 (by decide)
  have h20 : sharp10BlockSum sharp10Inputs20 55 = sharp10Values20 := h 19 (by decide)
  have h21 : sharp10BlockSum sharp10Inputs21 55 = sharp10Values21 := h 20 (by decide)
  have h22 : sharp10BlockSum sharp10Inputs22 55 = sharp10Values22 := h 21 (by decide)
  have h23 : sharp10BlockSum sharp10Inputs23 55 = sharp10Values23 := h 22 (by decide)
  have h24 : sharp10BlockSum sharp10Inputs24 55 = sharp10Values24 := h 23 (by decide)
  have h25 : sharp10BlockSum sharp10Inputs25 55 = sharp10Values25 := h 24 (by decide)
  have h26 : sharp10BlockSum sharp10Inputs26 55 = sharp10Values26 := h 25 (by decide)
  have h27 : sharp10BlockSum sharp10Inputs27 55 = sharp10Values27 := h 26 (by decide)
  have h28 : sharp10BlockSum sharp10Inputs28 55 = sharp10Values28 := h 27 (by decide)
  have h29 : sharp10BlockSum sharp10Inputs29 55 = sharp10Values29 := h 28 (by decide)
  have h30 : sharp10BlockSum sharp10Inputs30 55 = sharp10Values30 := h 29 (by decide)
  have h31 : sharp10BlockSum sharp10Inputs31 55 = sharp10Values31 := h 30 (by decide)
  obtain ⟨i,hi⟩ := i
  interval_cases i
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h17).2.2.2 (sharp10_block_parts h17).2.2.1
      sharp10_scalar_L_36
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h18).1 (sharp10_block_parts h17).2.2.2
      sharp10_scalar_L_37
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h18).2.1 (sharp10_block_parts h18).1
      sharp10_scalar_L_38
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h18).2.2.1 (sharp10_block_parts h18).2.1
      sharp10_scalar_L_39
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h18).2.2.2 (sharp10_block_parts h18).2.2.1
      sharp10_scalar_L_40
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h19).1 (sharp10_block_parts h18).2.2.2
      sharp10_scalar_L_41
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h19).2.1 (sharp10_block_parts h19).1
      sharp10_scalar_L_42
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h19).2.2.1 (sharp10_block_parts h19).2.1
      sharp10_scalar_L_43
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h19).2.2.2 (sharp10_block_parts h19).2.2.1
      sharp10_scalar_L_44
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h20).1 (sharp10_block_parts h19).2.2.2
      sharp10_scalar_L_45
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h20).2.1 (sharp10_block_parts h20).1
      sharp10_scalar_L_46
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h20).2.2.1 (sharp10_block_parts h20).2.1
      sharp10_scalar_L_47
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h20).2.2.2 (sharp10_block_parts h20).2.2.1
      sharp10_scalar_L_48
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h21).1 (sharp10_block_parts h20).2.2.2
      sharp10_scalar_L_49
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h21).2.1 (sharp10_block_parts h21).1
      sharp10_scalar_L_50
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h21).2.2.1 (sharp10_block_parts h21).2.1
      sharp10_scalar_L_51
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h21).2.2.2 (sharp10_block_parts h21).2.2.1
      sharp10_scalar_L_52
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h22).1 (sharp10_block_parts h21).2.2.2
      sharp10_scalar_L_53
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h22).2.1 (sharp10_block_parts h22).1
      sharp10_scalar_L_54
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h22).2.2.1 (sharp10_block_parts h22).2.1
      sharp10_scalar_L_55
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h22).2.2.2 (sharp10_block_parts h22).2.2.1
      sharp10_scalar_L_56
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h23).1 (sharp10_block_parts h22).2.2.2
      sharp10_scalar_L_57
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h23).2.1 (sharp10_block_parts h23).1
      sharp10_scalar_L_58
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h23).2.2.1 (sharp10_block_parts h23).2.1
      sharp10_scalar_L_59
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h23).2.2.2 (sharp10_block_parts h23).2.2.1
      sharp10_scalar_L_60
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h24).1 (sharp10_block_parts h23).2.2.2
      sharp10_scalar_L_61
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h24).2.1 (sharp10_block_parts h24).1
      sharp10_scalar_L_62
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h24).2.2.1 (sharp10_block_parts h24).2.1
      sharp10_scalar_L_63
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h24).2.2.2 (sharp10_block_parts h24).2.2.1
      sharp10_scalar_L_64
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h25).1 (sharp10_block_parts h24).2.2.2
      sharp10_scalar_L_65
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h25).2.1 (sharp10_block_parts h25).1
      sharp10_scalar_L_66
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h25).2.2.1 (sharp10_block_parts h25).2.1
      sharp10_scalar_L_67
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h25).2.2.2 (sharp10_block_parts h25).2.2.1
      sharp10_scalar_L_68
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h26).1 (sharp10_block_parts h25).2.2.2
      sharp10_scalar_L_69
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h26).2.1 (sharp10_block_parts h26).1
      sharp10_scalar_L_70
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h26).2.2.1 (sharp10_block_parts h26).2.1
      sharp10_scalar_L_71
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h26).2.2.2 (sharp10_block_parts h26).2.2.1
      sharp10_scalar_L_72
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h27).1 (sharp10_block_parts h26).2.2.2
      sharp10_scalar_L_73
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h27).2.1 (sharp10_block_parts h27).1
      sharp10_scalar_L_74
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h27).2.2.1 (sharp10_block_parts h27).2.1
      sharp10_scalar_L_75
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h27).2.2.2 (sharp10_block_parts h27).2.2.1
      sharp10_scalar_L_76
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h28).1 (sharp10_block_parts h27).2.2.2
      sharp10_scalar_L_77
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h28).2.1 (sharp10_block_parts h28).1
      sharp10_scalar_L_78
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h28).2.2.1 (sharp10_block_parts h28).2.1
      sharp10_scalar_L_79
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h28).2.2.2 (sharp10_block_parts h28).2.2.1
      sharp10_scalar_L_80
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h29).1 (sharp10_block_parts h28).2.2.2
      sharp10_scalar_L_81
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h29).2.1 (sharp10_block_parts h29).1
      sharp10_scalar_L_82
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h29).2.2.1 (sharp10_block_parts h29).2.1
      sharp10_scalar_L_83
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h29).2.2.2 (sharp10_block_parts h29).2.2.1
      sharp10_scalar_L_84
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h30).1 (sharp10_block_parts h29).2.2.2
      sharp10_scalar_L_85
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h30).2.1 (sharp10_block_parts h30).1
      sharp10_scalar_L_86
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h30).2.2.1 (sharp10_block_parts h30).2.1
      sharp10_scalar_L_87
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h30).2.2.2 (sharp10_block_parts h30).2.2.1
      sharp10_scalar_L_88
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h31).1 (sharp10_block_parts h30).2.2.2
      sharp10_scalar_L_89

theorem sharp10_join_T (h : Sharp10Matched) (i : Fin 90) :
    Sharp10Check (sharp10Ti (i.val+1)) (sharp10Ti (i.val+0)) := by
  have h31 : sharp10BlockSum sharp10Inputs31 55 = sharp10Values31 := h 30 (by decide)
  have h32 : sharp10BlockSum sharp10Inputs32 55 = sharp10Values32 := h 31 (by decide)
  have h33 : sharp10BlockSum sharp10Inputs33 55 = sharp10Values33 := h 32 (by decide)
  have h34 : sharp10BlockSum sharp10Inputs34 55 = sharp10Values34 := h 33 (by decide)
  have h35 : sharp10BlockSum sharp10Inputs35 55 = sharp10Values35 := h 34 (by decide)
  have h36 : sharp10BlockSum sharp10Inputs36 55 = sharp10Values36 := h 35 (by decide)
  have h37 : sharp10BlockSum sharp10Inputs37 55 = sharp10Values37 := h 36 (by decide)
  have h38 : sharp10BlockSum sharp10Inputs38 55 = sharp10Values38 := h 37 (by decide)
  have h39 : sharp10BlockSum sharp10Inputs39 55 = sharp10Values39 := h 38 (by decide)
  have h40 : sharp10BlockSum sharp10Inputs40 55 = sharp10Values40 := h 39 (by decide)
  have h41 : sharp10BlockSum sharp10Inputs41 55 = sharp10Values41 := h 40 (by decide)
  have h42 : sharp10BlockSum sharp10Inputs42 55 = sharp10Values42 := h 41 (by decide)
  have h43 : sharp10BlockSum sharp10Inputs43 55 = sharp10Values43 := h 42 (by decide)
  have h44 : sharp10BlockSum sharp10Inputs44 55 = sharp10Values44 := h 43 (by decide)
  have h45 : sharp10BlockSum sharp10Inputs45 55 = sharp10Values45 := h 44 (by decide)
  have h46 : sharp10BlockSum sharp10Inputs46 55 = sharp10Values46 := h 45 (by decide)
  have h47 : sharp10BlockSum sharp10Inputs47 55 = sharp10Values47 := h 46 (by decide)
  have h48 : sharp10BlockSum sharp10Inputs48 55 = sharp10Values48 := h 47 (by decide)
  have h49 : sharp10BlockSum sharp10Inputs49 55 = sharp10Values49 := h 48 (by decide)
  have h50 : sharp10BlockSum sharp10Inputs50 55 = sharp10Values50 := h 49 (by decide)
  have h51 : sharp10BlockSum sharp10Inputs51 55 = sharp10Values51 := h 50 (by decide)
  have h52 : sharp10BlockSum sharp10Inputs52 55 = sharp10Values52 := h 51 (by decide)
  have h53 : sharp10BlockSum sharp10Inputs53 55 = sharp10Values53 := h 52 (by decide)
  obtain ⟨i,hi⟩ := i
  interval_cases i
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h31).2.2.1 (sharp10_block_parts h31).2.1
      sharp10_scalar_T_00
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h31).2.2.2 (sharp10_block_parts h31).2.2.1
      sharp10_scalar_T_01
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h32).1 (sharp10_block_parts h31).2.2.2
      sharp10_scalar_T_02
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h32).2.1 (sharp10_block_parts h32).1
      sharp10_scalar_T_03
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h32).2.2.1 (sharp10_block_parts h32).2.1
      sharp10_scalar_T_04
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h32).2.2.2 (sharp10_block_parts h32).2.2.1
      sharp10_scalar_T_05
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h33).1 (sharp10_block_parts h32).2.2.2
      sharp10_scalar_T_06
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h33).2.1 (sharp10_block_parts h33).1
      sharp10_scalar_T_07
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h33).2.2.1 (sharp10_block_parts h33).2.1
      sharp10_scalar_T_08
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h33).2.2.2 (sharp10_block_parts h33).2.2.1
      sharp10_scalar_T_09
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h34).1 (sharp10_block_parts h33).2.2.2
      sharp10_scalar_T_10
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h34).2.1 (sharp10_block_parts h34).1
      sharp10_scalar_T_11
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h34).2.2.1 (sharp10_block_parts h34).2.1
      sharp10_scalar_T_12
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h34).2.2.2 (sharp10_block_parts h34).2.2.1
      sharp10_scalar_T_13
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h35).1 (sharp10_block_parts h34).2.2.2
      sharp10_scalar_T_14
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h35).2.1 (sharp10_block_parts h35).1
      sharp10_scalar_T_15
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h35).2.2.1 (sharp10_block_parts h35).2.1
      sharp10_scalar_T_16
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h35).2.2.2 (sharp10_block_parts h35).2.2.1
      sharp10_scalar_T_17
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h36).1 (sharp10_block_parts h35).2.2.2
      sharp10_scalar_T_18
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h36).2.1 (sharp10_block_parts h36).1
      sharp10_scalar_T_19
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h36).2.2.1 (sharp10_block_parts h36).2.1
      sharp10_scalar_T_20
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h36).2.2.2 (sharp10_block_parts h36).2.2.1
      sharp10_scalar_T_21
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h37).1 (sharp10_block_parts h36).2.2.2
      sharp10_scalar_T_22
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h37).2.1 (sharp10_block_parts h37).1
      sharp10_scalar_T_23
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h37).2.2.1 (sharp10_block_parts h37).2.1
      sharp10_scalar_T_24
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h37).2.2.2 (sharp10_block_parts h37).2.2.1
      sharp10_scalar_T_25
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h38).1 (sharp10_block_parts h37).2.2.2
      sharp10_scalar_T_26
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h38).2.1 (sharp10_block_parts h38).1
      sharp10_scalar_T_27
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h38).2.2.1 (sharp10_block_parts h38).2.1
      sharp10_scalar_T_28
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h38).2.2.2 (sharp10_block_parts h38).2.2.1
      sharp10_scalar_T_29
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h39).1 (sharp10_block_parts h38).2.2.2
      sharp10_scalar_T_30
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h39).2.1 (sharp10_block_parts h39).1
      sharp10_scalar_T_31
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h39).2.2.1 (sharp10_block_parts h39).2.1
      sharp10_scalar_T_32
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h39).2.2.2 (sharp10_block_parts h39).2.2.1
      sharp10_scalar_T_33
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h40).1 (sharp10_block_parts h39).2.2.2
      sharp10_scalar_T_34
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h40).2.1 (sharp10_block_parts h40).1
      sharp10_scalar_T_35
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h40).2.2.1 (sharp10_block_parts h40).2.1
      sharp10_scalar_T_36
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h40).2.2.2 (sharp10_block_parts h40).2.2.1
      sharp10_scalar_T_37
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h41).1 (sharp10_block_parts h40).2.2.2
      sharp10_scalar_T_38
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h41).2.1 (sharp10_block_parts h41).1
      sharp10_scalar_T_39
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h41).2.2.1 (sharp10_block_parts h41).2.1
      sharp10_scalar_T_40
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h41).2.2.2 (sharp10_block_parts h41).2.2.1
      sharp10_scalar_T_41
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h42).1 (sharp10_block_parts h41).2.2.2
      sharp10_scalar_T_42
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h42).2.1 (sharp10_block_parts h42).1
      sharp10_scalar_T_43
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h42).2.2.1 (sharp10_block_parts h42).2.1
      sharp10_scalar_T_44
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h42).2.2.2 (sharp10_block_parts h42).2.2.1
      sharp10_scalar_T_45
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h43).1 (sharp10_block_parts h42).2.2.2
      sharp10_scalar_T_46
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h43).2.1 (sharp10_block_parts h43).1
      sharp10_scalar_T_47
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h43).2.2.1 (sharp10_block_parts h43).2.1
      sharp10_scalar_T_48
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h43).2.2.2 (sharp10_block_parts h43).2.2.1
      sharp10_scalar_T_49
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h44).1 (sharp10_block_parts h43).2.2.2
      sharp10_scalar_T_50
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h44).2.1 (sharp10_block_parts h44).1
      sharp10_scalar_T_51
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h44).2.2.1 (sharp10_block_parts h44).2.1
      sharp10_scalar_T_52
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h44).2.2.2 (sharp10_block_parts h44).2.2.1
      sharp10_scalar_T_53
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h45).1 (sharp10_block_parts h44).2.2.2
      sharp10_scalar_T_54
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h45).2.1 (sharp10_block_parts h45).1
      sharp10_scalar_T_55
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h45).2.2.1 (sharp10_block_parts h45).2.1
      sharp10_scalar_T_56
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h45).2.2.2 (sharp10_block_parts h45).2.2.1
      sharp10_scalar_T_57
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h46).1 (sharp10_block_parts h45).2.2.2
      sharp10_scalar_T_58
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h46).2.1 (sharp10_block_parts h46).1
      sharp10_scalar_T_59
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h46).2.2.1 (sharp10_block_parts h46).2.1
      sharp10_scalar_T_60
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h46).2.2.2 (sharp10_block_parts h46).2.2.1
      sharp10_scalar_T_61
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h47).1 (sharp10_block_parts h46).2.2.2
      sharp10_scalar_T_62
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h47).2.1 (sharp10_block_parts h47).1
      sharp10_scalar_T_63
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h47).2.2.1 (sharp10_block_parts h47).2.1
      sharp10_scalar_T_64
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h47).2.2.2 (sharp10_block_parts h47).2.2.1
      sharp10_scalar_T_65
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h48).1 (sharp10_block_parts h47).2.2.2
      sharp10_scalar_T_66
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h48).2.1 (sharp10_block_parts h48).1
      sharp10_scalar_T_67
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h48).2.2.1 (sharp10_block_parts h48).2.1
      sharp10_scalar_T_68
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h48).2.2.2 (sharp10_block_parts h48).2.2.1
      sharp10_scalar_T_69
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h49).1 (sharp10_block_parts h48).2.2.2
      sharp10_scalar_T_70
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h49).2.1 (sharp10_block_parts h49).1
      sharp10_scalar_T_71
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h49).2.2.1 (sharp10_block_parts h49).2.1
      sharp10_scalar_T_72
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h49).2.2.2 (sharp10_block_parts h49).2.2.1
      sharp10_scalar_T_73
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h50).1 (sharp10_block_parts h49).2.2.2
      sharp10_scalar_T_74
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h50).2.1 (sharp10_block_parts h50).1
      sharp10_scalar_T_75
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h50).2.2.1 (sharp10_block_parts h50).2.1
      sharp10_scalar_T_76
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h50).2.2.2 (sharp10_block_parts h50).2.2.1
      sharp10_scalar_T_77
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h51).1 (sharp10_block_parts h50).2.2.2
      sharp10_scalar_T_78
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h51).2.1 (sharp10_block_parts h51).1
      sharp10_scalar_T_79
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h51).2.2.1 (sharp10_block_parts h51).2.1
      sharp10_scalar_T_80
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h51).2.2.2 (sharp10_block_parts h51).2.2.1
      sharp10_scalar_T_81
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h52).1 (sharp10_block_parts h51).2.2.2
      sharp10_scalar_T_82
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h52).2.1 (sharp10_block_parts h52).1
      sharp10_scalar_T_83
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h52).2.2.1 (sharp10_block_parts h52).2.1
      sharp10_scalar_T_84
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h52).2.2.2 (sharp10_block_parts h52).2.2.1
      sharp10_scalar_T_85
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h53).1 (sharp10_block_parts h52).2.2.2
      sharp10_scalar_T_86
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h53).2.1 (sharp10_block_parts h53).1
      sharp10_scalar_T_87
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h53).2.2.1 (sharp10_block_parts h53).2.1
      sharp10_scalar_T_88
  · exact sharp10_reuse sharp10_known_K (sharp10_block_parts h53).2.2.2 (sharp10_block_parts h53).2.2.1
      sharp10_scalar_T_89


theorem sharp10_outer_cells (h : Sharp10Matched) : Sharp10Reduced :=
  ⟨sharp10_join_R h,sharp10_join_L h,sharp10_join_T h⟩

theorem sharp10_match_uniform (h : Sharp10Matched) {x : ℝ} (ht : x ∈ Set.Icc (-2.35:ℝ) (32/15)) :
    x^2/10^16 ≤ sharp10F x :=
  sharp10_reduced_uniform (sharp10_outer_cells h) ht

theorem sharp10_match_center (h : Sharp10Matched) : Sharp9Center :=
  sharp10_reduced_center (sharp10_outer_cells h)

theorem sharp10_match_rank (h : Sharp10Matched) : RankThree triadOrder :=
  sharp10_reduced_rank (sharp10_outer_cells h)

theorem sharp10_match_iff (h : Sharp10Matched) {α : ℝ} (ha : 1 < α) : RankThree α ↔ triadOrder ≤ α :=
  sharp10_reduced_iff (sharp10_outer_cells h) ha

end Selection
