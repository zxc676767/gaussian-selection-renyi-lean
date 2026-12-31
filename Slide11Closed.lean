import Slide11Span
import Slide11Weights
import Slide11Nine00
import Slide11Nine01
import Slide11Nine02
import Slide11Nine03
import Slide11Nine04
import Slide11Nine05
import Slide11Nine06
import Slide11Nine07
import Slide11Nine08
import Slide11Nine09
import Slide11Nine10
import Slide11Nine11
import Slide11Nine12
import Slide11Nine13
import Slide11Nine14
import Slide11Nine15
import Slide11Nine16
import Slide11Nine17
import Slide11Nine18
import Slide11Nine19
import Slide11Nine20

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048


theorem slide11_span_1 : Slide11Span (11630495) (30000000) :=
  (slide11_interval (d := slide11Stored01) (y := (30000000)) slide11_weights
    slide11_column_01 slide11_fine_1).span

theorem slide11_span_2 : Slide11Span (11615877) (11630495) :=
  (slide11_interval (d := slide11Stored04) (y := (11630495)) slide11_weights
    slide11_column_04 slide11_fine_2).span

theorem slide11_span_3 : Slide11Span (8291892) (11615877) :=
  (slide11_interval (d := slide11Stored02) (y := (11615877)) slide11_weights
    slide11_column_02 slide11_fine_3).span

theorem slide11_span_4 : Slide11Span (8269678) (8291892) :=
  (slide11_interval (d := slide11Stored05) (y := (8291892)) slide11_weights
    slide11_column_05 slide11_fine_4).span

theorem slide11_span_5 : Slide11Span (6621587) (8269678) :=
  (slide11_interval (d := slide11Stored03) (y := (8269678)) slide11_weights
    slide11_column_03 slide11_fine_5).span

theorem slide11_span_6 : Slide11Span (6597708) (6621587) :=
  (slide11_interval (d := slide11Stored06) (y := (6621587)) slide11_weights
    slide11_column_06 slide11_fine_6).span

theorem slide11_span_7 : Slide11Span (5591182) (6597708) :=
  (slide11_interval (d := slide11Stored07) (y := (6597708)) slide11_weights
    slide11_column_07 slide11_fine_7).span

theorem slide11_span_8 : Slide11Span (4888886) (5591182) :=
  (slide11_interval (d := slide11Stored08) (y := (5591182)) slide11_weights
    slide11_column_08 slide11_fine_8).span

theorem slide11_span_9 : Slide11Span (4375036) (4888886) :=
  (slide11_interval (d := slide11Stored09) (y := (4888886)) slide11_weights
    slide11_column_09 slide11_fine_9).span

theorem slide11_span_10 : Slide11Span (3977040) (4375036) :=
  (slide11_interval (d := slide11Stored10) (y := (4375036)) slide11_weights
    slide11_column_10 slide11_fine_10).span

theorem slide11_span_11 : Slide11Span (3655593) (3977040) :=
  (slide11_interval (d := slide11Stored11) (y := (3977040)) slide11_weights
    slide11_column_11 slide11_fine_11).span

theorem slide11_span_12 : Slide11Span (3387366) (3655593) :=
  (slide11_interval (d := slide11Stored12) (y := (3655593)) slide11_weights
    slide11_column_12 slide11_fine_12).span

theorem slide11_span_13 : Slide11Span (3163529) (3387366) :=
  (slide11_interval (d := slide11Stored13) (y := (3387366)) slide11_weights
    slide11_column_13 slide11_fine_13).span

theorem slide11_span_14 : Slide11Span (2973354) (3163529) :=
  (slide11_interval (d := slide11Stored14) (y := (3163529)) slide11_weights
    slide11_column_14 slide11_fine_14).span

theorem slide11_span_15 : Slide11Span (2808913) (2973354) :=
  (slide11_interval (d := slide11Stored15) (y := (2973354)) slide11_weights
    slide11_column_15 slide11_fine_15).span

theorem slide11_span_16 : Slide11Span (2664944) (2808913) :=
  (slide11_interval (d := slide11Stored16) (y := (2808913)) slide11_weights
    slide11_column_16 slide11_fine_16).span

theorem slide11_span_17 : Slide11Span (2539265) (2664944) :=
  (slide11_interval (d := slide11Stored17) (y := (2664944)) slide11_weights
    slide11_column_17 slide11_fine_17).span

theorem slide11_span_18 : Slide11Span (2428325) (2539265) :=
  (slide11_interval (d := slide11Stored18) (y := (2539265)) slide11_weights
    slide11_column_18 slide11_fine_18).span

theorem slide11_span_19 : Slide11Span (2329455) (2428325) :=
  (slide11_interval (d := slide11Stored19) (y := (2428325)) slide11_weights
    slide11_column_19 slide11_fine_19).span

theorem slide11_span_20 : Slide11Span (2240585) (2329455) :=
  (slide11_interval (d := slide11Stored20) (y := (2329455)) slide11_weights
    slide11_column_20 slide11_fine_20).span

theorem slide11_span_21 : Slide11Span (2160097) (2240585) :=
  (slide11_interval (d := slide11Stored21) (y := (2240585)) slide11_weights
    slide11_column_21 slide11_fine_21).span

theorem slide11_span_22 : Slide11Span (2086704) (2160097) :=
  (slide11_interval (d := slide11Stored22) (y := (2160097)) slide11_weights
    slide11_column_22 slide11_fine_22).span

theorem slide11_span_23 : Slide11Span (2019368) (2086704) :=
  (slide11_interval (d := slide11Stored23) (y := (2086704)) slide11_weights
    slide11_column_23 slide11_fine_23).span

theorem slide11_span_24 : Slide11Span (1957242) (2019368) :=
  (slide11_interval (d := slide11Stored24) (y := (2019368)) slide11_weights
    slide11_column_24 slide11_fine_24).span

theorem slide11_span_25 : Slide11Span (1899624) (1957242) :=
  (slide11_interval (d := slide11Stored25) (y := (1957242)) slide11_weights
    slide11_column_25 slide11_fine_25).span

theorem slide11_span_26 : Slide11Span (1845936) (1899624) :=
  (slide11_interval (d := slide11Stored26) (y := (1899624)) slide11_weights
    slide11_column_26 slide11_fine_26).span

theorem slide11_span_27 : Slide11Span (1795692) (1845936) :=
  (slide11_interval (d := slide11Stored27) (y := (1845936)) slide11_weights
    slide11_column_27 slide11_fine_27).span

theorem slide11_span_28 : Slide11Span (1748477) (1795692) :=
  (slide11_interval (d := slide11Stored28) (y := (1795692)) slide11_weights
    slide11_column_28 slide11_fine_28).span

theorem slide11_span_29 : Slide11Span (1703933) (1748477) :=
  (slide11_interval (d := slide11Stored29) (y := (1748477)) slide11_weights
    slide11_column_29 slide11_fine_29).span

theorem slide11_span_30 : Slide11Span (1661756) (1703933) :=
  (slide11_interval (d := slide11Stored30) (y := (1703933)) slide11_weights
    slide11_column_30 slide11_fine_30).span

theorem slide11_span_31 : Slide11Span (1621695) (1661756) :=
  (slide11_interval (d := slide11Stored31) (y := (1661756)) slide11_weights
    slide11_column_31 slide11_fine_31).span

theorem slide11_span_32 : Slide11Span (1583521) (1621695) :=
  (slide11_interval (d := slide11Stored32) (y := (1621695)) slide11_weights
    slide11_column_32 slide11_fine_32).span

theorem slide11_span_33 : Slide11Span (1547258) (1583521) :=
  (slide11_interval (d := slide11Stored33) (y := (1583521)) slide11_weights
    slide11_column_33 slide11_fine_33).span

theorem slide11_span_34 : Slide11Span (1512929) (1547258) :=
  (slide11_interval (d := slide11Stored34) (y := (1547258)) slide11_weights
    slide11_column_34 slide11_fine_34).span

theorem slide11_span_35 : Slide11Span (1480336) (1512929) :=
  (slide11_interval (d := slide11Stored35) (y := (1512929)) slide11_weights
    slide11_column_35 slide11_fine_35).span

theorem slide11_span_36 : Slide11Span (1449306) (1480336) :=
  (slide11_interval (d := slide11Stored36) (y := (1480336)) slide11_weights
    slide11_column_36 slide11_fine_36).span

theorem slide11_span_37 : Slide11Span (1419697) (1449306) :=
  (slide11_interval (d := slide11Stored37) (y := (1449306)) slide11_weights
    slide11_column_37 slide11_fine_37).span

theorem slide11_span_38 : Slide11Span (1391378) (1419697) :=
  (slide11_interval (d := slide11Stored38) (y := (1419697)) slide11_weights
    slide11_column_38 slide11_fine_38).span

theorem slide11_span_39 : Slide11Span (1364240) (1391378) :=
  (slide11_interval (d := slide11Stored39) (y := (1391378)) slide11_weights
    slide11_column_39 slide11_fine_39).span

theorem slide11_span_40 : Slide11Span (1338173) (1364240) :=
  (slide11_interval (d := slide11Stored40) (y := (1364240)) slide11_weights
    slide11_column_40 slide11_fine_40).span

theorem slide11_span_41 : Slide11Span (1313090) (1338173) :=
  (slide11_interval (d := slide11Stored41) (y := (1338173)) slide11_weights
    slide11_column_41 slide11_fine_41).span

theorem slide11_span_42 : Slide11Span (1288938) (1313090) :=
  (slide11_interval (d := slide11Stored42) (y := (1313090)) slide11_weights
    slide11_column_42 slide11_fine_42).span

theorem slide11_span_43 : Slide11Span (1265758) (1288938) :=
  (slide11_interval (d := slide11Stored43) (y := (1288938)) slide11_weights
    slide11_column_43 slide11_fine_43).span

theorem slide11_span_44 : Slide11Span (1243477) (1265758) :=
  (slide11_interval (d := slide11Stored44) (y := (1265758)) slide11_weights
    slide11_column_44 slide11_fine_44).span

theorem slide11_span_45 : Slide11Span (1222027) (1243477) :=
  (slide11_interval (d := slide11Stored45) (y := (1243477)) slide11_weights
    slide11_column_45 slide11_fine_45).span

theorem slide11_span_46 : Slide11Span (1201343) (1222027) :=
  (slide11_interval (d := slide11Stored46) (y := (1222027)) slide11_weights
    slide11_column_46 slide11_fine_46).span

theorem slide11_span_47 : Slide11Span (1181360) (1201343) :=
  (slide11_interval (d := slide11Stored47) (y := (1201343)) slide11_weights
    slide11_column_47 slide11_fine_47).span

theorem slide11_span_48 : Slide11Span (1162033) (1181360) :=
  (slide11_interval (d := slide11Stored48) (y := (1181360)) slide11_weights
    slide11_column_48 slide11_fine_48).span

theorem slide11_span_49 : Slide11Span (1143309) (1162033) :=
  (slide11_interval (d := slide11Stored49) (y := (1162033)) slide11_weights
    slide11_column_49 slide11_fine_49).span

theorem slide11_span_50 : Slide11Span (1125143) (1143309) :=
  (slide11_interval (d := slide11Stored50) (y := (1143309)) slide11_weights
    slide11_column_50 slide11_fine_50).span

theorem slide11_span_51 : Slide11Span (1107492) (1125143) :=
  (slide11_interval (d := slide11Stored51) (y := (1125143)) slide11_weights
    slide11_column_51 slide11_fine_51).span

theorem slide11_span_52 : Slide11Span (1090323) (1107492) :=
  (slide11_interval (d := slide11Stored52) (y := (1107492)) slide11_weights
    slide11_column_52 slide11_fine_52).span

theorem slide11_span_53 : Slide11Span (1073602) (1090323) :=
  (slide11_interval (d := slide11Stored53) (y := (1090323)) slide11_weights
    slide11_column_53 slide11_fine_53).span

theorem slide11_span_54 : Slide11Span (1057298) (1073602) :=
  (slide11_interval (d := slide11Stored54) (y := (1073602)) slide11_weights
    slide11_column_54 slide11_fine_54).span

theorem slide11_span_55 : Slide11Span (1041377) (1057298) :=
  (slide11_interval (d := slide11Stored55) (y := (1057298)) slide11_weights
    slide11_column_55 slide11_fine_55).span

theorem slide11_span_56 : Slide11Span (1025817) (1041377) :=
  (slide11_interval (d := slide11Stored56) (y := (1041377)) slide11_weights
    slide11_column_56 slide11_fine_56).span

theorem slide11_span_57 : Slide11Span (1010586) (1025817) :=
  (slide11_interval (d := slide11Stored57) (y := (1025817)) slide11_weights
    slide11_column_57 slide11_fine_57).span

theorem slide11_span_58 : Slide11Span (995661) (1010586) :=
  (slide11_interval (d := slide11Stored58) (y := (1010586)) slide11_weights
    slide11_column_58 slide11_fine_58).span

theorem slide11_span_59 : Slide11Span (981021) (995661) :=
  (slide11_interval (d := slide11Stored59) (y := (995661)) slide11_weights
    slide11_column_59 slide11_fine_59).span

theorem slide11_span_60 : Slide11Span (966644) (981021) :=
  (slide11_interval (d := slide11Stored60) (y := (981021)) slide11_weights
    slide11_column_60 slide11_fine_60).span

theorem slide11_span_61 : Slide11Span (952508) (966644) :=
  (slide11_interval (d := slide11Stored61) (y := (966644)) slide11_weights
    slide11_column_61 slide11_fine_61).span

theorem slide11_span_62 : Slide11Span (938602) (952508) :=
  (slide11_interval (d := slide11Stored62) (y := (952508)) slide11_weights
    slide11_column_62 slide11_fine_62).span

theorem slide11_span_63 : Slide11Span (924904) (938602) :=
  (slide11_interval (d := slide11Stored63) (y := (938602)) slide11_weights
    slide11_column_63 slide11_fine_63).span

theorem slide11_span_64 : Slide11Span (911392) (924904) :=
  (slide11_interval (d := slide11Stored64) (y := (924904)) slide11_weights
    slide11_column_64 slide11_fine_64).span

theorem slide11_span_65 : Slide11Span (898055) (911392) :=
  (slide11_interval (d := slide11Stored65) (y := (911392)) slide11_weights
    slide11_column_65 slide11_fine_65).span

theorem slide11_span_66 : Slide11Span (884883) (898055) :=
  (slide11_interval (d := slide11Stored66) (y := (898055)) slide11_weights
    slide11_column_66 slide11_fine_66).span

theorem slide11_span_67 : Slide11Span (871853) (884883) :=
  (slide11_interval (d := slide11Stored67) (y := (884883)) slide11_weights
    slide11_column_67 slide11_fine_67).span

theorem slide11_span_68 : Slide11Span (858954) (871853) :=
  (slide11_interval (d := slide11Stored68) (y := (871853)) slide11_weights
    slide11_column_68 slide11_fine_68).span

theorem slide11_span_69 : Slide11Span (846175) (858954) :=
  (slide11_interval (d := slide11Stored69) (y := (858954)) slide11_weights
    slide11_column_69 slide11_fine_69).span

theorem slide11_span_70 : Slide11Span (833506) (846175) :=
  (slide11_interval (d := slide11Stored70) (y := (846175)) slide11_weights
    slide11_column_70 slide11_fine_70).span

theorem slide11_span_71 : Slide11Span (820925) (833506) :=
  (slide11_interval (d := slide11Stored71) (y := (833506)) slide11_weights
    slide11_column_71 slide11_fine_71).span

theorem slide11_span_72 : Slide11Span (808496) (820925) :=
  (slide11_interval (d := slide11Stored72) (y := (820925)) slide11_weights
    slide11_column_72 slide11_fine_72).span

theorem slide11_span_73 : Slide11Span (796188) (808496) :=
  (slide11_interval (d := slide11Stored73) (y := (808496)) slide11_weights
    slide11_column_73 slide11_fine_73).span

theorem slide11_span_74 : Slide11Span (784001) (796188) :=
  (slide11_interval (d := slide11Stored74) (y := (796188)) slide11_weights
    slide11_column_74 slide11_fine_74).span

theorem slide11_span_75 : Slide11Span (771923) (784001) :=
  (slide11_interval (d := slide11Stored75) (y := (784001)) slide11_weights
    slide11_column_75 slide11_fine_75).span

theorem slide11_span_76 : Slide11Span (759944) (771923) :=
  (slide11_interval (d := slide11Stored76) (y := (771923)) slide11_weights
    slide11_column_76 slide11_fine_76).span

theorem slide11_span_77 : Slide11Span (748041) (759944) :=
  (slide11_interval (d := slide11Stored77) (y := (759944)) slide11_weights
    slide11_column_77 slide11_fine_77).span

theorem slide11_span_78 : Slide11Span (736214) (748041) :=
  (slide11_interval (d := slide11Stored78) (y := (748041)) slide11_weights
    slide11_column_78 slide11_fine_78).span

theorem slide11_span_79 : Slide11Span (724454) (736214) :=
  (slide11_interval (d := slide11Stored79) (y := (736214)) slide11_weights
    slide11_column_79 slide11_fine_79).span

theorem slide11_span_80 : Slide11Span (712748) (724454) :=
  (slide11_interval (d := slide11Stored80) (y := (724454)) slide11_weights
    slide11_column_80 slide11_fine_80).span

theorem slide11_span_81 : Slide11Span (701085) (712748) :=
  (slide11_interval (d := slide11Stored81) (y := (712748)) slide11_weights
    slide11_column_81 slide11_fine_81).span

theorem slide11_span_82 : Slide11Span (689456) (701085) :=
  (slide11_interval (d := slide11Stored82) (y := (701085)) slide11_weights
    slide11_column_82 slide11_fine_82).span

theorem slide11_span_83 : Slide11Span (677848) (689456) :=
  (slide11_interval (d := slide11Stored83) (y := (689456)) slide11_weights
    slide11_column_83 slide11_fine_83).span

theorem slide11_span_84 : Slide11Span (666251) (677848) :=
  (slide11_interval (d := slide11Stored84) (y := (677848)) slide11_weights
    slide11_column_84 slide11_fine_84).span

theorem slide11_span_85 : Slide11Span (654653) (666251) :=
  (slide11_interval (d := slide11Stored85) (y := (666251)) slide11_weights
    slide11_column_85 slide11_fine_85).span

theorem slide11_span_86 : Slide11Span (643077) (654653) :=
  (slide11_interval (d := slide11Stored86) (y := (654653)) slide11_weights
    slide11_column_86 slide11_fine_86).span

theorem slide11_span_87 : Slide11Span (631523) (643077) :=
  (slide11_interval (d := slide11Stored87) (y := (643077)) slide11_weights
    slide11_column_87 slide11_fine_87).span

theorem slide11_span_88 : Slide11Span (619991) (631523) :=
  (slide11_interval (d := slide11Stored88) (y := (631523)) slide11_weights
    slide11_column_88 slide11_fine_88).span

theorem slide11_span_89 : Slide11Span (608458) (619991) :=
  (slide11_interval (d := slide11Stored89) (y := (619991)) slide11_weights
    slide11_column_89 slide11_fine_89).span

theorem slide11_span_90 : Slide11Span (596915) (608458) :=
  (slide11_interval (d := slide11Stored90) (y := (608458)) slide11_weights
    slide11_column_90 slide11_fine_90).span

theorem slide11_span_91 : Slide11Span (585360) (596915) :=
  (slide11_interval (d := slide11Stored91) (y := (596915)) slide11_weights
    slide11_column_91 slide11_fine_91).span

theorem slide11_span_92 : Slide11Span (573783) (585360) :=
  (slide11_interval (d := slide11Stored92) (y := (585360)) slide11_weights
    slide11_column_92 slide11_fine_92).span

theorem slide11_span_93 : Slide11Span (562172) (573783) :=
  (slide11_interval (d := slide11Stored93) (y := (573783)) slide11_weights
    slide11_column_93 slide11_fine_93).span

theorem slide11_span_94 : Slide11Span (550518) (562172) :=
  (slide11_interval (d := slide11Stored94) (y := (562172)) slide11_weights
    slide11_column_94 slide11_fine_94).span

theorem slide11_span_95 : Slide11Span (538808) (550518) :=
  (slide11_interval (d := slide11Stored95) (y := (550518)) slide11_weights
    slide11_column_95 slide11_fine_95).span

theorem slide11_span_96 : Slide11Span (527033) (538808) :=
  (slide11_interval (d := slide11Stored96) (y := (538808)) slide11_weights
    slide11_column_96 slide11_fine_96).span

theorem slide11_span_97 : Slide11Span (515180) (527033) :=
  (slide11_interval (d := slide11Stored97) (y := (527033)) slide11_weights
    slide11_column_97 slide11_fine_97).span

theorem slide11_span_98 : Slide11Span (503250) (515180) :=
  (slide11_interval (d := slide11Stored98) (y := (515180)) slide11_weights
    slide11_column_98 slide11_fine_98).span

theorem slide11_span_99 : Slide11Span (491221) (503250) :=
  (slide11_interval (d := slide11Stored99) (y := (503250)) slide11_weights
    slide11_column_99 slide11_fine_99).span

theorem slide11_span_100 : Slide11Span (479093) (491221) :=
  (slide11_interval (d := slide11Stored100) (y := (491221)) slide11_weights
    slide11_column_100 slide11_fine_100).span

theorem slide11_span_101 : Slide11Span (466844) (479093) :=
  (slide11_interval (d := slide11Stored101) (y := (479093)) slide11_weights
    slide11_column_101 slide11_fine_101).span

theorem slide11_span_102 : Slide11Span (454463) (466844) :=
  (slide11_interval (d := slide11Stored102) (y := (466844)) slide11_weights
    slide11_column_102 slide11_fine_102).span

theorem slide11_span_103 : Slide11Span (441994) (454463) :=
  (slide11_interval (d := slide11Stored103) (y := (454463)) slide11_weights
    slide11_column_103 slide11_fine_103).span

theorem slide11_span_104 : Slide11Span (429415) (441994) :=
  (slide11_interval (d := slide11Stored104) (y := (441994)) slide11_weights
    slide11_column_104 slide11_fine_104).span

theorem slide11_span_105 : Slide11Span (416726) (429415) :=
  (slide11_interval (d := slide11Stored105) (y := (429415)) slide11_weights
    slide11_column_105 slide11_fine_105).span

theorem slide11_span_106 : Slide11Span (403916) (416726) :=
  (slide11_interval (d := slide11Stored106) (y := (416726)) slide11_weights
    slide11_column_106 slide11_fine_106).span

theorem slide11_span_107 : Slide11Span (390962) (403916) :=
  (slide11_interval (d := slide11Stored107) (y := (403916)) slide11_weights
    slide11_column_107 slide11_fine_107).span

theorem slide11_span_108 : Slide11Span (377855) (390962) :=
  (slide11_interval (d := slide11Stored108) (y := (390962)) slide11_weights
    slide11_column_108 slide11_fine_108).span

theorem slide11_span_109 : Slide11Span (364583) (377855) :=
  (slide11_interval (d := slide11Stored109) (y := (377855)) slide11_weights
    slide11_column_109 slide11_fine_109).span

theorem slide11_span_110 : Slide11Span (351135) (364583) :=
  (slide11_interval (d := slide11Stored110) (y := (364583)) slide11_weights
    slide11_column_110 slide11_fine_110).span

theorem slide11_span_111 : Slide11Span (337489) (351135) :=
  (slide11_interval (d := slide11Stored111) (y := (351135)) slide11_weights
    slide11_column_111 slide11_fine_111).span

theorem slide11_span_112 : Slide11Span (323633) (337489) :=
  (slide11_interval (d := slide11Stored112) (y := (337489)) slide11_weights
    slide11_column_112 slide11_fine_112).span

theorem slide11_span_113 : Slide11Span (309547) (323633) :=
  (slide11_interval (d := slide11Stored113) (y := (323633)) slide11_weights
    slide11_column_113 slide11_fine_113).span

theorem slide11_span_114 : Slide11Span (295220) (309547) :=
  (slide11_interval (d := slide11Stored114) (y := (309547)) slide11_weights
    slide11_column_114 slide11_fine_114).span

theorem slide11_span_115 : Slide11Span (280628) (295220) :=
  (slide11_interval (d := slide11Stored115) (y := (295220)) slide11_weights
    slide11_column_115 slide11_fine_115).span

theorem slide11_span_116 : Slide11Span (265750) (280628) :=
  (slide11_interval (d := slide11Stored116) (y := (280628)) slide11_weights
    slide11_column_116 slide11_fine_116).span

theorem slide11_span_117 : Slide11Span (250565) (265750) :=
  (slide11_interval (d := slide11Stored117) (y := (265750)) slide11_weights
    slide11_column_117 slide11_fine_117).span

theorem slide11_span_118 : Slide11Span (235061) (250565) :=
  (slide11_interval (d := slide11Stored118) (y := (250565)) slide11_weights
    slide11_column_118 slide11_fine_118).span

theorem slide11_span_119 : Slide11Span (219204) (235061) :=
  (slide11_interval (d := slide11Stored119) (y := (235061)) slide11_weights
    slide11_column_119 slide11_fine_119).span

theorem slide11_span_120 : Slide11Span (202964) (219204) :=
  (slide11_interval (d := slide11Stored120) (y := (219204)) slide11_weights
    slide11_column_120 slide11_fine_120).span

theorem slide11_span_121 : Slide11Span (186327) (202964) :=
  (slide11_interval (d := slide11Stored121) (y := (202964)) slide11_weights
    slide11_column_121 slide11_fine_121).span

theorem slide11_span_122 : Slide11Span (169372) (186327) :=
  (slide11_interval (d := slide11Stored122) (y := (186327)) slide11_weights
    slide11_column_122 slide11_fine_122).span

theorem slide11_span_123 : Slide11Span (152087) (169372) :=
  (slide11_interval (d := slide11Stored123) (y := (169372)) slide11_weights
    slide11_column_123 slide11_fine_123).span

theorem slide11_span_124 : Slide11Span (134461) (152087) :=
  (slide11_interval (d := slide11Stored124) (y := (152087)) slide11_weights
    slide11_column_124 slide11_fine_124).span

theorem slide11_span_125 : Slide11Span (116450) (134461) :=
  (slide11_interval (d := slide11Stored125) (y := (134461)) slide11_weights
    slide11_column_125 slide11_fine_125).span

theorem slide11_span_126 : Slide11Span (98033) (116450) :=
  (slide11_interval (d := slide11Stored126) (y := (116450)) slide11_weights
    slide11_column_126 slide11_fine_126).span

theorem slide11_span_127 : Slide11Span (79176) (98033) :=
  (slide11_interval (d := slide11Stored127) (y := (98033)) slide11_weights
    slide11_column_127 slide11_fine_127).span

theorem slide11_span_128 : Slide11Span (59847) (79176) :=
  (slide11_interval (d := slide11Stored128) (y := (79176)) slide11_weights
    slide11_column_128 slide11_fine_128).span

theorem slide11_span_129 : Slide11Span (40011) (59847) :=
  (slide11_interval (d := slide11Stored129) (y := (59847)) slide11_weights
    slide11_column_129 slide11_fine_129).span

theorem slide11_span_130 : Slide11Span (19627) (40011) :=
  (slide11_interval (d := slide11Stored130) (y := (40011)) slide11_weights
    slide11_column_130 slide11_fine_130).span

theorem slide11_span_131 : Slide11Span (-1362) (19627) :=
  (slide11_interval (d := slide11Stored131) (y := (19627)) slide11_weights
    slide11_column_131 slide11_fine_131).span

theorem slide11_span_132 : Slide11Span (-22989) (-1362) :=
  (slide11_interval (d := slide11Stored132) (y := (-1362)) slide11_weights
    slide11_column_132 slide11_fine_132).span

theorem slide11_span_133 : Slide11Span (-45307) (-22989) :=
  (slide11_interval (d := slide11Stored133) (y := (-22989)) slide11_weights
    slide11_column_133 slide11_fine_133).span

theorem slide11_span_134 : Slide11Span (-68384) (-45307) :=
  (slide11_interval (d := slide11Stored134) (y := (-45307)) slide11_weights
    slide11_column_134 slide11_fine_134).span

theorem slide11_span_135 : Slide11Span (-92274) (-68384) :=
  (slide11_interval (d := slide11Stored135) (y := (-68384)) slide11_weights
    slide11_column_135 slide11_fine_135).span

theorem slide11_span_136 : Slide11Span (-117043) (-92274) :=
  (slide11_interval (d := slide11Stored136) (y := (-92274)) slide11_weights
    slide11_column_136 slide11_fine_136).span

theorem slide11_span_137 : Slide11Span (-142756) (-117043) :=
  (slide11_interval (d := slide11Stored137) (y := (-117043)) slide11_weights
    slide11_column_137 slide11_fine_137).span

theorem slide11_span_138 : Slide11Span (-169514) (-142756) :=
  (slide11_interval (d := slide11Stored138) (y := (-142756)) slide11_weights
    slide11_column_138 slide11_fine_138).span

theorem slide11_span_139 : Slide11Span (-197392) (-169514) :=
  (slide11_interval (d := slide11Stored139) (y := (-169514)) slide11_weights
    slide11_column_139 slide11_fine_139).span

theorem slide11_span_140 : Slide11Span (-226500) (-197392) :=
  (slide11_interval (d := slide11Stored140) (y := (-197392)) slide11_weights
    slide11_column_140 slide11_fine_140).span

theorem slide11_span_141 : Slide11Span (-256937) (-226500) :=
  (slide11_interval (d := slide11Stored141) (y := (-226500)) slide11_weights
    slide11_column_141 slide11_fine_141).span

theorem slide11_span_142 : Slide11Span (-288835) (-256937) :=
  (slide11_interval (d := slide11Stored142) (y := (-256937)) slide11_weights
    slide11_column_142 slide11_fine_142).span

theorem slide11_span_143 : Slide11Span (-322336) (-288835) :=
  (slide11_interval (d := slide11Stored143) (y := (-288835)) slide11_weights
    slide11_column_143 slide11_fine_143).span

theorem slide11_span_144 : Slide11Span (-357594) (-322336) :=
  (slide11_interval (d := slide11Stored144) (y := (-322336)) slide11_weights
    slide11_column_144 slide11_fine_144).span

theorem slide11_span_145 : Slide11Span (-394785) (-357594) :=
  (slide11_interval (d := slide11Stored145) (y := (-357594)) slide11_weights
    slide11_column_145 slide11_fine_145).span

theorem slide11_span_146 : Slide11Span (-434105) (-394785) :=
  (slide11_interval (d := slide11Stored146) (y := (-394785)) slide11_weights
    slide11_column_146 slide11_fine_146).span

theorem slide11_span_147 : Slide11Span (-475775) (-434105) :=
  (slide11_interval (d := slide11Stored147) (y := (-434105)) slide11_weights
    slide11_column_147 slide11_fine_147).span

theorem slide11_span_148 : Slide11Span (-520056) (-475775) :=
  (slide11_interval (d := slide11Stored148) (y := (-475775)) slide11_weights
    slide11_column_148 slide11_fine_148).span

theorem slide11_span_149 : Slide11Span (-567246) (-520056) :=
  (slide11_interval (d := slide11Stored149) (y := (-520056)) slide11_weights
    slide11_column_149 slide11_fine_149).span

theorem slide11_span_150 : Slide11Span (-617683) (-567246) :=
  (slide11_interval (d := slide11Stored150) (y := (-567246)) slide11_weights
    slide11_column_150 slide11_fine_150).span

theorem slide11_span_151 : Slide11Span (-671763) (-617683) :=
  (slide11_interval (d := slide11Stored151) (y := (-617683)) slide11_weights
    slide11_column_151 slide11_fine_151).span

theorem slide11_span_152 : Slide11Span (-729548) (-671763) :=
  (slide11_interval (d := slide11Stored152) (y := (-671763)) slide11_weights
    slide11_column_152 slide11_fine_152).span

theorem slide11_span_153 : Slide11Span (-791203) (-729548) :=
  (slide11_interval (d := slide11Stored153) (y := (-729548)) slide11_weights
    slide11_column_153 slide11_fine_153).span

theorem slide11_span_154 : Slide11Span (-857229) (-791203) :=
  (slide11_interval (d := slide11Stored154) (y := (-791203)) slide11_weights
    slide11_column_154 slide11_fine_154).span

theorem slide11_span_155 : Slide11Span (-928218) (-857229) :=
  (slide11_interval (d := slide11Stored155) (y := (-857229)) slide11_weights
    slide11_column_155 slide11_fine_155).span

theorem slide11_span_156 : Slide11Span (-1004867) (-928218) :=
  (slide11_interval (d := slide11Stored156) (y := (-928218)) slide11_weights
    slide11_column_156 slide11_fine_156).span

theorem slide11_span_157 : Slide11Span (-1088007) (-1004867) :=
  (slide11_interval (d := slide11Stored157) (y := (-1004867)) slide11_weights
    slide11_column_157 slide11_fine_157).span

theorem slide11_span_158 : Slide11Span (-1178628) (-1088007) :=
  (slide11_interval (d := slide11Stored158) (y := (-1088007)) slide11_weights
    slide11_column_158 slide11_fine_158).span

theorem slide11_span_159 : Slide11Span (-1277917) (-1178628) :=
  (slide11_interval (d := slide11Stored159) (y := (-1178628)) slide11_weights
    slide11_column_159 slide11_fine_159).span

theorem slide11_span_160 : Slide11Span (-1387333) (-1277917) :=
  (slide11_interval (d := slide11Stored160) (y := (-1277917)) slide11_weights
    slide11_column_160 slide11_fine_160).span

theorem slide11_span_161 : Slide11Span (-1508655) (-1387333) :=
  (slide11_interval (d := slide11Stored161) (y := (-1387333)) slide11_weights
    slide11_column_161 slide11_fine_161).span

theorem slide11_span_162 : Slide11Span (-1642224) (-1508655) :=
  (slide11_interval (d := slide11Stored162) (y := (-1508655)) slide11_weights
    slide11_column_162 slide11_fine_162).span

theorem slide11_span_163 : Slide11Span (-1789859) (-1642224) :=
  (slide11_interval (d := slide11Stored163) (y := (-1642224)) slide11_weights
    slide11_column_163 slide11_fine_163).span

theorem slide11_span_164 : Slide11Span (-1954344) (-1789859) :=
  (slide11_interval (d := slide11Stored164) (y := (-1789859)) slide11_weights
    slide11_column_164 slide11_fine_164).span

theorem slide11_span_165 : Slide11Span (-2139184) (-1954344) :=
  (slide11_interval (d := slide11Stored165) (y := (-1954344)) slide11_weights
    slide11_column_165 slide11_fine_165).span

theorem slide11_span_166 : Slide11Span (-2348879) (-2139184) :=
  (slide11_interval (d := slide11Stored166) (y := (-2139184)) slide11_weights
    slide11_column_166 slide11_fine_166).span

theorem slide11_span_167 : Slide11Span (-2589296) (-2348879) :=
  (slide11_interval (d := slide11Stored167) (y := (-2348879)) slide11_weights
    slide11_column_167 slide11_fine_167).span

theorem slide11_span_168 : Slide11Span (-2868190) (-2589296) :=
  (slide11_interval (d := slide11Stored168) (y := (-2589296)) slide11_weights
    slide11_column_168 slide11_fine_168).span

theorem slide11_span_169 : Slide11Span (-3196000) (-2868190) :=
  (slide11_interval (d := slide11Stored169) (y := (-2868190)) slide11_weights
    slide11_column_169 slide11_fine_169).span

theorem slide11_span_170 : Slide11Span (-3587095) (-3196000) :=
  (slide11_interval (d := slide11Stored170) (y := (-3196000)) slide11_weights
    slide11_column_170 slide11_fine_170).span

theorem slide11_span_171 : Slide11Span (-4052103) (-3587095) :=
  (slide11_interval (d := slide11Stored171) (y := (-3587095)) slide11_weights
    slide11_column_171 slide11_fine_171).span

theorem slide11_span_172 : Slide11Span (-4614492) (-4052103) :=
  (slide11_interval (d := slide11Stored172) (y := (-4052103)) slide11_weights
    slide11_column_172 slide11_fine_172).span

theorem slide11_span_173 : Slide11Span (-5304874) (-4614492) :=
  (slide11_interval (d := slide11Stored173) (y := (-4614492)) slide11_weights
    slide11_column_173 slide11_fine_173).span

theorem slide11_span_174 : Slide11Span (-6146360) (-5304874) :=
  (slide11_interval (d := slide11Stored174) (y := (-5304874)) slide11_weights
    slide11_column_174 slide11_fine_174).span

theorem slide11_span_175 : Slide11Span (-7194936) (-6146360) :=
  (slide11_interval (d := slide11Stored175) (y := (-6146360)) slide11_weights
    slide11_column_175 slide11_fine_175).span

theorem slide11_span_176 : Slide11Span (-8530696) (-7194936) :=
  (slide11_interval (d := slide11Stored176) (y := (-7194936)) slide11_weights
    slide11_column_176 slide11_fine_176).span

theorem slide11_span_177 : Slide11Span (-10265675) (-8530696) :=
  (slide11_interval (d := slide11Stored177) (y := (-8530696)) slide11_weights
    slide11_column_177 slide11_fine_177).span

theorem slide11_span_178 : Slide11Span (-12525922) (-10265675) :=
  (slide11_interval (d := slide11Stored178) (y := (-10265675)) slide11_weights
    slide11_column_178 slide11_fine_178).span

theorem slide11_span_179 : Slide11Span (-15319723) (-12525922) :=
  (slide11_interval (d := slide11Stored179) (y := (-12525922)) slide11_weights
    slide11_column_179 slide11_fine_179).span

theorem slide11_span_180 : Slide11Span (-18552399) (-15319723) :=
  (slide11_interval (d := slide11Stored180) (y := (-15319723)) slide11_weights
    slide11_column_180 slide11_fine_180).span

theorem slide11_span_181 : Slide11Span (-21863922) (-18552399) :=
  (slide11_interval (d := slide11Stored181) (y := (-18552399)) slide11_weights
    slide11_column_181 slide11_fine_181).span

theorem slide11_span_182 : Slide11Span (-24776291) (-21863922) :=
  (slide11_interval (d := slide11Stored182) (y := (-21863922)) slide11_weights
    slide11_column_182 slide11_fine_182).span

theorem slide11_span_183 : Slide11Span (-26929080) (-24776291) :=
  (slide11_interval (d := slide11Stored183) (y := (-24776291)) slide11_weights
    slide11_column_183 slide11_fine_183).span

theorem slide11_span_184 : Slide11Span (-28331470) (-26929080) :=
  (slide11_interval (d := slide11Stored184) (y := (-26929080)) slide11_weights
    slide11_column_184 slide11_fine_184).span

theorem slide11_span_185 : Slide11Span (-29154399) (-28331470) :=
  (slide11_interval (d := slide11Stored185) (y := (-28331470)) slide11_weights
    slide11_column_185 slide11_fine_185).span

theorem slide11_span_186 : Slide11Span (-29607441) (-29154399) :=
  (slide11_interval (d := slide11Stored186) (y := (-29154399)) slide11_weights
    slide11_column_186 slide11_fine_186).span

theorem slide11_span_187 : Slide11Span (-29848882) (-29607441) :=
  (slide11_interval (d := slide11Stored187) (y := (-29607441)) slide11_weights
    slide11_column_187 slide11_fine_187).span

theorem slide11_span_188 : Slide11Span (-29975309) (-29848882) :=
  (slide11_interval (d := slide11Stored188) (y := (-29848882)) slide11_weights
    slide11_column_188 slide11_fine_188).span

theorem slide11_span_189 : Slide11Span (-30000000) (-29975309) :=
  (slide11_interval (d := slide11Stored189) (y := (-29975309)) slide11_weights
    slide11_column_189 slide11_fine_189).span

theorem slide11_nine_0 : Slide11Span (4375036) (30000000) :=
  slide11_span_9.join (
    slide11_span_8.join (
    slide11_span_7.join (
    slide11_span_6.join (
    slide11_span_5.join (
    slide11_span_4.join (
    slide11_span_3.join (
    slide11_span_2.join (
    slide11_span_1))))))))

theorem slide11_nine_1 : Slide11Span (2428325) (4375036) :=
  slide11_span_18.join (
    slide11_span_17.join (
    slide11_span_16.join (
    slide11_span_15.join (
    slide11_span_14.join (
    slide11_span_13.join (
    slide11_span_12.join (
    slide11_span_11.join (
    slide11_span_10))))))))

theorem slide11_nine_2 : Slide11Span (1795692) (2428325) :=
  slide11_span_27.join (
    slide11_span_26.join (
    slide11_span_25.join (
    slide11_span_24.join (
    slide11_span_23.join (
    slide11_span_22.join (
    slide11_span_21.join (
    slide11_span_20.join (
    slide11_span_19))))))))

theorem slide11_nine_3 : Slide11Span (1449306) (1795692) :=
  slide11_span_36.join (
    slide11_span_35.join (
    slide11_span_34.join (
    slide11_span_33.join (
    slide11_span_32.join (
    slide11_span_31.join (
    slide11_span_30.join (
    slide11_span_29.join (
    slide11_span_28))))))))

theorem slide11_nine_4 : Slide11Span (1222027) (1449306) :=
  slide11_span_45.join (
    slide11_span_44.join (
    slide11_span_43.join (
    slide11_span_42.join (
    slide11_span_41.join (
    slide11_span_40.join (
    slide11_span_39.join (
    slide11_span_38.join (
    slide11_span_37))))))))

theorem slide11_nine_5 : Slide11Span (1057298) (1222027) :=
  slide11_span_54.join (
    slide11_span_53.join (
    slide11_span_52.join (
    slide11_span_51.join (
    slide11_span_50.join (
    slide11_span_49.join (
    slide11_span_48.join (
    slide11_span_47.join (
    slide11_span_46))))))))

theorem slide11_nine_6 : Slide11Span (924904) (1057298) :=
  slide11_span_63.join (
    slide11_span_62.join (
    slide11_span_61.join (
    slide11_span_60.join (
    slide11_span_59.join (
    slide11_span_58.join (
    slide11_span_57.join (
    slide11_span_56.join (
    slide11_span_55))))))))

theorem slide11_nine_7 : Slide11Span (808496) (924904) :=
  slide11_span_72.join (
    slide11_span_71.join (
    slide11_span_70.join (
    slide11_span_69.join (
    slide11_span_68.join (
    slide11_span_67.join (
    slide11_span_66.join (
    slide11_span_65.join (
    slide11_span_64))))))))

theorem slide11_nine_8 : Slide11Span (701085) (808496) :=
  slide11_span_81.join (
    slide11_span_80.join (
    slide11_span_79.join (
    slide11_span_78.join (
    slide11_span_77.join (
    slide11_span_76.join (
    slide11_span_75.join (
    slide11_span_74.join (
    slide11_span_73))))))))

theorem slide11_nine_9 : Slide11Span (596915) (701085) :=
  slide11_span_90.join (
    slide11_span_89.join (
    slide11_span_88.join (
    slide11_span_87.join (
    slide11_span_86.join (
    slide11_span_85.join (
    slide11_span_84.join (
    slide11_span_83.join (
    slide11_span_82))))))))

theorem slide11_nine_10 : Slide11Span (491221) (596915) :=
  slide11_span_99.join (
    slide11_span_98.join (
    slide11_span_97.join (
    slide11_span_96.join (
    slide11_span_95.join (
    slide11_span_94.join (
    slide11_span_93.join (
    slide11_span_92.join (
    slide11_span_91))))))))

theorem slide11_nine_11 : Slide11Span (377855) (491221) :=
  slide11_span_108.join (
    slide11_span_107.join (
    slide11_span_106.join (
    slide11_span_105.join (
    slide11_span_104.join (
    slide11_span_103.join (
    slide11_span_102.join (
    slide11_span_101.join (
    slide11_span_100))))))))

theorem slide11_nine_12 : Slide11Span (250565) (377855) :=
  slide11_span_117.join (
    slide11_span_116.join (
    slide11_span_115.join (
    slide11_span_114.join (
    slide11_span_113.join (
    slide11_span_112.join (
    slide11_span_111.join (
    slide11_span_110.join (
    slide11_span_109))))))))

theorem slide11_nine_13 : Slide11Span (98033) (250565) :=
  slide11_span_126.join (
    slide11_span_125.join (
    slide11_span_124.join (
    slide11_span_123.join (
    slide11_span_122.join (
    slide11_span_121.join (
    slide11_span_120.join (
    slide11_span_119.join (
    slide11_span_118))))))))

theorem slide11_nine_14 : Slide11Span (-92274) (98033) :=
  slide11_span_135.join (
    slide11_span_134.join (
    slide11_span_133.join (
    slide11_span_132.join (
    slide11_span_131.join (
    slide11_span_130.join (
    slide11_span_129.join (
    slide11_span_128.join (
    slide11_span_127))))))))

theorem slide11_nine_15 : Slide11Span (-357594) (-92274) :=
  slide11_span_144.join (
    slide11_span_143.join (
    slide11_span_142.join (
    slide11_span_141.join (
    slide11_span_140.join (
    slide11_span_139.join (
    slide11_span_138.join (
    slide11_span_137.join (
    slide11_span_136))))))))

theorem slide11_nine_16 : Slide11Span (-791203) (-357594) :=
  slide11_span_153.join (
    slide11_span_152.join (
    slide11_span_151.join (
    slide11_span_150.join (
    slide11_span_149.join (
    slide11_span_148.join (
    slide11_span_147.join (
    slide11_span_146.join (
    slide11_span_145))))))))

theorem slide11_nine_17 : Slide11Span (-1642224) (-791203) :=
  slide11_span_162.join (
    slide11_span_161.join (
    slide11_span_160.join (
    slide11_span_159.join (
    slide11_span_158.join (
    slide11_span_157.join (
    slide11_span_156.join (
    slide11_span_155.join (
    slide11_span_154))))))))

theorem slide11_nine_18 : Slide11Span (-4052103) (-1642224) :=
  slide11_span_171.join (
    slide11_span_170.join (
    slide11_span_169.join (
    slide11_span_168.join (
    slide11_span_167.join (
    slide11_span_166.join (
    slide11_span_165.join (
    slide11_span_164.join (
    slide11_span_163))))))))

theorem slide11_nine_19 : Slide11Span (-18552399) (-4052103) :=
  slide11_span_180.join (
    slide11_span_179.join (
    slide11_span_178.join (
    slide11_span_177.join (
    slide11_span_176.join (
    slide11_span_175.join (
    slide11_span_174.join (
    slide11_span_173.join (
    slide11_span_172))))))))

theorem slide11_nine_20 : Slide11Span (-30000000) (-18552399) :=
  slide11_span_189.join (
    slide11_span_188.join (
    slide11_span_187.join (
    slide11_span_186.join (
    slide11_span_185.join (
    slide11_span_184.join (
    slide11_span_183.join (
    slide11_span_182.join (
    slide11_span_181))))))))

theorem slide11_closed : Slide11Span (-30000000) 30000000 :=
  slide11_nine_20.join (
    slide11_nine_19.join (
    slide11_nine_18.join (
    slide11_nine_17.join (
    slide11_nine_16.join (
    slide11_nine_15.join (
    slide11_nine_14.join (
    slide11_nine_13.join (
    slide11_nine_12.join (
    slide11_nine_11.join (
    slide11_nine_10.join (
    slide11_nine_9.join (
    slide11_nine_8.join (
    slide11_nine_7.join (
    slide11_nine_6.join (
    slide11_nine_5.join (
    slide11_nine_4.join (
    slide11_nine_3.join (
    slide11_nine_2.join (
    slide11_nine_1.join (
    slide11_nine_0))))))))))))))))))))

end Selection
