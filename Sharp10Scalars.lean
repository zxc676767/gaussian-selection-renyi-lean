import Sharp10Candidates

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048

/- Arithmetic comparisons on the proposed boxes only. -/
theorem sharp10_scalar_R_29 :
    sharp10Run sharp10StoredK (sharp10Ri 29) (sharp10Ri 30) sharp10Values01.1 sharp10Values01.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_30 :
    sharp10Run sharp10StoredK (sharp10Ri 30) (sharp10Ri 31) sharp10Values01.2.1 sharp10Values01.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_31 :
    sharp10Run sharp10StoredK (sharp10Ri 31) (sharp10Ri 32) sharp10Values01.2.2.1 sharp10Values01.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_R_32 :
    sharp10Run sharp10StoredK (sharp10Ri 32) (sharp10Ri 33) sharp10Values01.2.2.2 sharp10Values02.1 = true := by decide +kernel
theorem sharp10_scalar_R_33 :
    sharp10Run sharp10StoredK (sharp10Ri 33) (sharp10Ri 34) sharp10Values02.1 sharp10Values02.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_34 :
    sharp10Run sharp10StoredK (sharp10Ri 34) (sharp10Ri 35) sharp10Values02.2.1 sharp10Values02.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_35 :
    sharp10Run sharp10StoredK (sharp10Ri 35) (sharp10Ri 36) sharp10Values02.2.2.1 sharp10Values02.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_R_36 :
    sharp10Run sharp10StoredK (sharp10Ri 36) (sharp10Ri 37) sharp10Values02.2.2.2 sharp10Values03.1 = true := by decide +kernel
theorem sharp10_scalar_R_37 :
    sharp10Run sharp10StoredK (sharp10Ri 37) (sharp10Ri 38) sharp10Values03.1 sharp10Values03.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_38 :
    sharp10Run sharp10StoredK (sharp10Ri 38) (sharp10Ri 39) sharp10Values03.2.1 sharp10Values03.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_39 :
    sharp10Run sharp10StoredK (sharp10Ri 39) (sharp10Ri 40) sharp10Values03.2.2.1 sharp10Values03.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_R_40 :
    sharp10Run sharp10StoredK (sharp10Ri 40) (sharp10Ri 41) sharp10Values03.2.2.2 sharp10Values04.1 = true := by decide +kernel
theorem sharp10_scalar_R_41 :
    sharp10Run sharp10StoredK (sharp10Ri 41) (sharp10Ri 42) sharp10Values04.1 sharp10Values04.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_42 :
    sharp10Run sharp10StoredK (sharp10Ri 42) (sharp10Ri 43) sharp10Values04.2.1 sharp10Values04.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_43 :
    sharp10Run sharp10StoredK (sharp10Ri 43) (sharp10Ri 44) sharp10Values04.2.2.1 sharp10Values04.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_R_44 :
    sharp10Run sharp10StoredK (sharp10Ri 44) (sharp10Ri 45) sharp10Values04.2.2.2 sharp10Values05.1 = true := by decide +kernel
theorem sharp10_scalar_R_45 :
    sharp10Run sharp10StoredK (sharp10Ri 45) (sharp10Ri 46) sharp10Values05.1 sharp10Values05.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_46 :
    sharp10Run sharp10StoredK (sharp10Ri 46) (sharp10Ri 47) sharp10Values05.2.1 sharp10Values05.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_47 :
    sharp10Run sharp10StoredK (sharp10Ri 47) (sharp10Ri 48) sharp10Values05.2.2.1 sharp10Values05.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_R_48 :
    sharp10Run sharp10StoredK (sharp10Ri 48) (sharp10Ri 49) sharp10Values05.2.2.2 sharp10Values06.1 = true := by decide +kernel
theorem sharp10_scalar_R_49 :
    sharp10Run sharp10StoredK (sharp10Ri 49) (sharp10Ri 50) sharp10Values06.1 sharp10Values06.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_50 :
    sharp10Run sharp10StoredK (sharp10Ri 50) (sharp10Ri 51) sharp10Values06.2.1 sharp10Values06.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_51 :
    sharp10Run sharp10StoredK (sharp10Ri 51) (sharp10Ri 52) sharp10Values06.2.2.1 sharp10Values06.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_R_52 :
    sharp10Run sharp10StoredK (sharp10Ri 52) (sharp10Ri 53) sharp10Values06.2.2.2 sharp10Values07.1 = true := by decide +kernel
theorem sharp10_scalar_R_53 :
    sharp10Run sharp10StoredK (sharp10Ri 53) (sharp10Ri 54) sharp10Values07.1 sharp10Values07.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_54 :
    sharp10Run sharp10StoredK (sharp10Ri 54) (sharp10Ri 55) sharp10Values07.2.1 sharp10Values07.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_55 :
    sharp10Run sharp10StoredK (sharp10Ri 55) (sharp10Ri 56) sharp10Values07.2.2.1 sharp10Values07.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_R_56 :
    sharp10Run sharp10StoredK (sharp10Ri 56) (sharp10Ri 57) sharp10Values07.2.2.2 sharp10Values08.1 = true := by decide +kernel
theorem sharp10_scalar_R_57 :
    sharp10Run sharp10StoredK (sharp10Ri 57) (sharp10Ri 58) sharp10Values08.1 sharp10Values08.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_58 :
    sharp10Run sharp10StoredK (sharp10Ri 58) (sharp10Ri 59) sharp10Values08.2.1 sharp10Values08.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_59 :
    sharp10Run sharp10StoredK (sharp10Ri 59) (sharp10Ri 60) sharp10Values08.2.2.1 sharp10Values08.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_R_60 :
    sharp10Run sharp10StoredK (sharp10Ri 60) (sharp10Ri 61) sharp10Values08.2.2.2 sharp10Values09.1 = true := by decide +kernel
theorem sharp10_scalar_R_61 :
    sharp10Run sharp10StoredK (sharp10Ri 61) (sharp10Ri 62) sharp10Values09.1 sharp10Values09.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_62 :
    sharp10Run sharp10StoredK (sharp10Ri 62) (sharp10Ri 63) sharp10Values09.2.1 sharp10Values09.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_63 :
    sharp10Run sharp10StoredK (sharp10Ri 63) (sharp10Ri 64) sharp10Values09.2.2.1 sharp10Values09.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_R_64 :
    sharp10Run sharp10StoredK (sharp10Ri 64) (sharp10Ri 65) sharp10Values09.2.2.2 sharp10Values10.1 = true := by decide +kernel
theorem sharp10_scalar_R_65 :
    sharp10Run sharp10StoredK (sharp10Ri 65) (sharp10Ri 66) sharp10Values10.1 sharp10Values10.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_66 :
    sharp10Run sharp10StoredK (sharp10Ri 66) (sharp10Ri 67) sharp10Values10.2.1 sharp10Values10.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_67 :
    sharp10Run sharp10StoredK (sharp10Ri 67) (sharp10Ri 68) sharp10Values10.2.2.1 sharp10Values10.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_R_68 :
    sharp10Run sharp10StoredK (sharp10Ri 68) (sharp10Ri 69) sharp10Values10.2.2.2 sharp10Values11.1 = true := by decide +kernel
theorem sharp10_scalar_R_69 :
    sharp10Run sharp10StoredK (sharp10Ri 69) (sharp10Ri 70) sharp10Values11.1 sharp10Values11.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_70 :
    sharp10Run sharp10StoredK (sharp10Ri 70) (sharp10Ri 71) sharp10Values11.2.1 sharp10Values11.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_71 :
    sharp10Run sharp10StoredK (sharp10Ri 71) (sharp10Ri 72) sharp10Values11.2.2.1 sharp10Values11.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_R_72 :
    sharp10Run sharp10StoredK (sharp10Ri 72) (sharp10Ri 73) sharp10Values11.2.2.2 sharp10Values12.1 = true := by decide +kernel
theorem sharp10_scalar_R_73 :
    sharp10Run sharp10StoredK (sharp10Ri 73) (sharp10Ri 74) sharp10Values12.1 sharp10Values12.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_74 :
    sharp10Run sharp10StoredK (sharp10Ri 74) (sharp10Ri 75) sharp10Values12.2.1 sharp10Values12.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_75 :
    sharp10Run sharp10StoredK (sharp10Ri 75) (sharp10Ri 76) sharp10Values12.2.2.1 sharp10Values12.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_R_76 :
    sharp10Run sharp10StoredK (sharp10Ri 76) (sharp10Ri 77) sharp10Values12.2.2.2 sharp10Values13.1 = true := by decide +kernel
theorem sharp10_scalar_R_77 :
    sharp10Run sharp10StoredK (sharp10Ri 77) (sharp10Ri 78) sharp10Values13.1 sharp10Values13.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_78 :
    sharp10Run sharp10StoredK (sharp10Ri 78) (sharp10Ri 79) sharp10Values13.2.1 sharp10Values13.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_79 :
    sharp10Run sharp10StoredK (sharp10Ri 79) (sharp10Ri 80) sharp10Values13.2.2.1 sharp10Values13.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_R_80 :
    sharp10Run sharp10StoredK (sharp10Ri 80) (sharp10Ri 81) sharp10Values13.2.2.2 sharp10Values14.1 = true := by decide +kernel
theorem sharp10_scalar_R_81 :
    sharp10Run sharp10StoredK (sharp10Ri 81) (sharp10Ri 82) sharp10Values14.1 sharp10Values14.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_82 :
    sharp10Run sharp10StoredK (sharp10Ri 82) (sharp10Ri 83) sharp10Values14.2.1 sharp10Values14.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_83 :
    sharp10Run sharp10StoredK (sharp10Ri 83) (sharp10Ri 84) sharp10Values14.2.2.1 sharp10Values14.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_R_84 :
    sharp10Run sharp10StoredK (sharp10Ri 84) (sharp10Ri 85) sharp10Values14.2.2.2 sharp10Values15.1 = true := by decide +kernel
theorem sharp10_scalar_R_85 :
    sharp10Run sharp10StoredK (sharp10Ri 85) (sharp10Ri 86) sharp10Values15.1 sharp10Values15.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_86 :
    sharp10Run sharp10StoredK (sharp10Ri 86) (sharp10Ri 87) sharp10Values15.2.1 sharp10Values15.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_87 :
    sharp10Run sharp10StoredK (sharp10Ri 87) (sharp10Ri 88) sharp10Values15.2.2.1 sharp10Values15.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_R_88 :
    sharp10Run sharp10StoredK (sharp10Ri 88) (sharp10Ri 89) sharp10Values15.2.2.2 sharp10Values16.1 = true := by decide +kernel
theorem sharp10_scalar_R_89 :
    sharp10Run sharp10StoredK (sharp10Ri 89) (sharp10Ri 90) sharp10Values16.1 sharp10Values16.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_90 :
    sharp10Run sharp10StoredK (sharp10Ri 90) (sharp10Ri 91) sharp10Values16.2.1 sharp10Values16.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_R_91 :
    sharp10Run sharp10StoredK (sharp10Ri 91) (sharp10Ri 92) sharp10Values16.2.2.1 sharp10Values16.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_R_92 :
    sharp10Run sharp10StoredK (sharp10Ri 92) (sharp10Ri 93) sharp10Values16.2.2.2 sharp10Values17.1 = true := by decide +kernel
theorem sharp10_scalar_R_93 :
    sharp10Run sharp10StoredK (sharp10Ri 93) (sharp10Ri 94) sharp10Values17.1 sharp10Values17.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_36 :
    sharp10Run sharp10StoredK (sharp10Li 37) (sharp10Li 36) sharp10Values17.2.2.2 sharp10Values17.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_37 :
    sharp10Run sharp10StoredK (sharp10Li 38) (sharp10Li 37) sharp10Values18.1 sharp10Values17.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_L_38 :
    sharp10Run sharp10StoredK (sharp10Li 39) (sharp10Li 38) sharp10Values18.2.1 sharp10Values18.1 = true := by decide +kernel
theorem sharp10_scalar_L_39 :
    sharp10Run sharp10StoredK (sharp10Li 40) (sharp10Li 39) sharp10Values18.2.2.1 sharp10Values18.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_40 :
    sharp10Run sharp10StoredK (sharp10Li 41) (sharp10Li 40) sharp10Values18.2.2.2 sharp10Values18.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_41 :
    sharp10Run sharp10StoredK (sharp10Li 42) (sharp10Li 41) sharp10Values19.1 sharp10Values18.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_L_42 :
    sharp10Run sharp10StoredK (sharp10Li 43) (sharp10Li 42) sharp10Values19.2.1 sharp10Values19.1 = true := by decide +kernel
theorem sharp10_scalar_L_43 :
    sharp10Run sharp10StoredK (sharp10Li 44) (sharp10Li 43) sharp10Values19.2.2.1 sharp10Values19.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_44 :
    sharp10Run sharp10StoredK (sharp10Li 45) (sharp10Li 44) sharp10Values19.2.2.2 sharp10Values19.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_45 :
    sharp10Run sharp10StoredK (sharp10Li 46) (sharp10Li 45) sharp10Values20.1 sharp10Values19.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_L_46 :
    sharp10Run sharp10StoredK (sharp10Li 47) (sharp10Li 46) sharp10Values20.2.1 sharp10Values20.1 = true := by decide +kernel
theorem sharp10_scalar_L_47 :
    sharp10Run sharp10StoredK (sharp10Li 48) (sharp10Li 47) sharp10Values20.2.2.1 sharp10Values20.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_48 :
    sharp10Run sharp10StoredK (sharp10Li 49) (sharp10Li 48) sharp10Values20.2.2.2 sharp10Values20.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_49 :
    sharp10Run sharp10StoredK (sharp10Li 50) (sharp10Li 49) sharp10Values21.1 sharp10Values20.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_L_50 :
    sharp10Run sharp10StoredK (sharp10Li 51) (sharp10Li 50) sharp10Values21.2.1 sharp10Values21.1 = true := by decide +kernel
theorem sharp10_scalar_L_51 :
    sharp10Run sharp10StoredK (sharp10Li 52) (sharp10Li 51) sharp10Values21.2.2.1 sharp10Values21.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_52 :
    sharp10Run sharp10StoredK (sharp10Li 53) (sharp10Li 52) sharp10Values21.2.2.2 sharp10Values21.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_53 :
    sharp10Run sharp10StoredK (sharp10Li 54) (sharp10Li 53) sharp10Values22.1 sharp10Values21.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_L_54 :
    sharp10Run sharp10StoredK (sharp10Li 55) (sharp10Li 54) sharp10Values22.2.1 sharp10Values22.1 = true := by decide +kernel
theorem sharp10_scalar_L_55 :
    sharp10Run sharp10StoredK (sharp10Li 56) (sharp10Li 55) sharp10Values22.2.2.1 sharp10Values22.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_56 :
    sharp10Run sharp10StoredK (sharp10Li 57) (sharp10Li 56) sharp10Values22.2.2.2 sharp10Values22.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_57 :
    sharp10Run sharp10StoredK (sharp10Li 58) (sharp10Li 57) sharp10Values23.1 sharp10Values22.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_L_58 :
    sharp10Run sharp10StoredK (sharp10Li 59) (sharp10Li 58) sharp10Values23.2.1 sharp10Values23.1 = true := by decide +kernel
theorem sharp10_scalar_L_59 :
    sharp10Run sharp10StoredK (sharp10Li 60) (sharp10Li 59) sharp10Values23.2.2.1 sharp10Values23.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_60 :
    sharp10Run sharp10StoredK (sharp10Li 61) (sharp10Li 60) sharp10Values23.2.2.2 sharp10Values23.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_61 :
    sharp10Run sharp10StoredK (sharp10Li 62) (sharp10Li 61) sharp10Values24.1 sharp10Values23.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_L_62 :
    sharp10Run sharp10StoredK (sharp10Li 63) (sharp10Li 62) sharp10Values24.2.1 sharp10Values24.1 = true := by decide +kernel
theorem sharp10_scalar_L_63 :
    sharp10Run sharp10StoredK (sharp10Li 64) (sharp10Li 63) sharp10Values24.2.2.1 sharp10Values24.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_64 :
    sharp10Run sharp10StoredK (sharp10Li 65) (sharp10Li 64) sharp10Values24.2.2.2 sharp10Values24.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_65 :
    sharp10Run sharp10StoredK (sharp10Li 66) (sharp10Li 65) sharp10Values25.1 sharp10Values24.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_L_66 :
    sharp10Run sharp10StoredK (sharp10Li 67) (sharp10Li 66) sharp10Values25.2.1 sharp10Values25.1 = true := by decide +kernel
theorem sharp10_scalar_L_67 :
    sharp10Run sharp10StoredK (sharp10Li 68) (sharp10Li 67) sharp10Values25.2.2.1 sharp10Values25.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_68 :
    sharp10Run sharp10StoredK (sharp10Li 69) (sharp10Li 68) sharp10Values25.2.2.2 sharp10Values25.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_69 :
    sharp10Run sharp10StoredK (sharp10Li 70) (sharp10Li 69) sharp10Values26.1 sharp10Values25.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_L_70 :
    sharp10Run sharp10StoredK (sharp10Li 71) (sharp10Li 70) sharp10Values26.2.1 sharp10Values26.1 = true := by decide +kernel
theorem sharp10_scalar_L_71 :
    sharp10Run sharp10StoredK (sharp10Li 72) (sharp10Li 71) sharp10Values26.2.2.1 sharp10Values26.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_72 :
    sharp10Run sharp10StoredK (sharp10Li 73) (sharp10Li 72) sharp10Values26.2.2.2 sharp10Values26.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_73 :
    sharp10Run sharp10StoredK (sharp10Li 74) (sharp10Li 73) sharp10Values27.1 sharp10Values26.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_L_74 :
    sharp10Run sharp10StoredK (sharp10Li 75) (sharp10Li 74) sharp10Values27.2.1 sharp10Values27.1 = true := by decide +kernel
theorem sharp10_scalar_L_75 :
    sharp10Run sharp10StoredK (sharp10Li 76) (sharp10Li 75) sharp10Values27.2.2.1 sharp10Values27.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_76 :
    sharp10Run sharp10StoredK (sharp10Li 77) (sharp10Li 76) sharp10Values27.2.2.2 sharp10Values27.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_77 :
    sharp10Run sharp10StoredK (sharp10Li 78) (sharp10Li 77) sharp10Values28.1 sharp10Values27.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_L_78 :
    sharp10Run sharp10StoredK (sharp10Li 79) (sharp10Li 78) sharp10Values28.2.1 sharp10Values28.1 = true := by decide +kernel
theorem sharp10_scalar_L_79 :
    sharp10Run sharp10StoredK (sharp10Li 80) (sharp10Li 79) sharp10Values28.2.2.1 sharp10Values28.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_80 :
    sharp10Run sharp10StoredK (sharp10Li 81) (sharp10Li 80) sharp10Values28.2.2.2 sharp10Values28.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_81 :
    sharp10Run sharp10StoredK (sharp10Li 82) (sharp10Li 81) sharp10Values29.1 sharp10Values28.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_L_82 :
    sharp10Run sharp10StoredK (sharp10Li 83) (sharp10Li 82) sharp10Values29.2.1 sharp10Values29.1 = true := by decide +kernel
theorem sharp10_scalar_L_83 :
    sharp10Run sharp10StoredK (sharp10Li 84) (sharp10Li 83) sharp10Values29.2.2.1 sharp10Values29.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_84 :
    sharp10Run sharp10StoredK (sharp10Li 85) (sharp10Li 84) sharp10Values29.2.2.2 sharp10Values29.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_85 :
    sharp10Run sharp10StoredK (sharp10Li 86) (sharp10Li 85) sharp10Values30.1 sharp10Values29.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_L_86 :
    sharp10Run sharp10StoredK (sharp10Li 87) (sharp10Li 86) sharp10Values30.2.1 sharp10Values30.1 = true := by decide +kernel
theorem sharp10_scalar_L_87 :
    sharp10Run sharp10StoredK (sharp10Li 88) (sharp10Li 87) sharp10Values30.2.2.1 sharp10Values30.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_88 :
    sharp10Run sharp10StoredK (sharp10Li 89) (sharp10Li 88) sharp10Values30.2.2.2 sharp10Values30.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_L_89 :
    sharp10Run sharp10StoredK (sharp10Li 90) (sharp10Li 89) sharp10Values31.1 sharp10Values30.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_T_00 :
    sharp10Run sharp10StoredK (sharp10Ti 1) (sharp10Ti 0) sharp10Values31.2.2.1 sharp10Values31.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_01 :
    sharp10Run sharp10StoredK (sharp10Ti 2) (sharp10Ti 1) sharp10Values31.2.2.2 sharp10Values31.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_02 :
    sharp10Run sharp10StoredK (sharp10Ti 3) (sharp10Ti 2) sharp10Values32.1 sharp10Values31.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_T_03 :
    sharp10Run sharp10StoredK (sharp10Ti 4) (sharp10Ti 3) sharp10Values32.2.1 sharp10Values32.1 = true := by decide +kernel
theorem sharp10_scalar_T_04 :
    sharp10Run sharp10StoredK (sharp10Ti 5) (sharp10Ti 4) sharp10Values32.2.2.1 sharp10Values32.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_05 :
    sharp10Run sharp10StoredK (sharp10Ti 6) (sharp10Ti 5) sharp10Values32.2.2.2 sharp10Values32.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_06 :
    sharp10Run sharp10StoredK (sharp10Ti 7) (sharp10Ti 6) sharp10Values33.1 sharp10Values32.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_T_07 :
    sharp10Run sharp10StoredK (sharp10Ti 8) (sharp10Ti 7) sharp10Values33.2.1 sharp10Values33.1 = true := by decide +kernel
theorem sharp10_scalar_T_08 :
    sharp10Run sharp10StoredK (sharp10Ti 9) (sharp10Ti 8) sharp10Values33.2.2.1 sharp10Values33.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_09 :
    sharp10Run sharp10StoredK (sharp10Ti 10) (sharp10Ti 9) sharp10Values33.2.2.2 sharp10Values33.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_10 :
    sharp10Run sharp10StoredK (sharp10Ti 11) (sharp10Ti 10) sharp10Values34.1 sharp10Values33.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_T_11 :
    sharp10Run sharp10StoredK (sharp10Ti 12) (sharp10Ti 11) sharp10Values34.2.1 sharp10Values34.1 = true := by decide +kernel
theorem sharp10_scalar_T_12 :
    sharp10Run sharp10StoredK (sharp10Ti 13) (sharp10Ti 12) sharp10Values34.2.2.1 sharp10Values34.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_13 :
    sharp10Run sharp10StoredK (sharp10Ti 14) (sharp10Ti 13) sharp10Values34.2.2.2 sharp10Values34.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_14 :
    sharp10Run sharp10StoredK (sharp10Ti 15) (sharp10Ti 14) sharp10Values35.1 sharp10Values34.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_T_15 :
    sharp10Run sharp10StoredK (sharp10Ti 16) (sharp10Ti 15) sharp10Values35.2.1 sharp10Values35.1 = true := by decide +kernel
theorem sharp10_scalar_T_16 :
    sharp10Run sharp10StoredK (sharp10Ti 17) (sharp10Ti 16) sharp10Values35.2.2.1 sharp10Values35.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_17 :
    sharp10Run sharp10StoredK (sharp10Ti 18) (sharp10Ti 17) sharp10Values35.2.2.2 sharp10Values35.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_18 :
    sharp10Run sharp10StoredK (sharp10Ti 19) (sharp10Ti 18) sharp10Values36.1 sharp10Values35.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_T_19 :
    sharp10Run sharp10StoredK (sharp10Ti 20) (sharp10Ti 19) sharp10Values36.2.1 sharp10Values36.1 = true := by decide +kernel
theorem sharp10_scalar_T_20 :
    sharp10Run sharp10StoredK (sharp10Ti 21) (sharp10Ti 20) sharp10Values36.2.2.1 sharp10Values36.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_21 :
    sharp10Run sharp10StoredK (sharp10Ti 22) (sharp10Ti 21) sharp10Values36.2.2.2 sharp10Values36.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_22 :
    sharp10Run sharp10StoredK (sharp10Ti 23) (sharp10Ti 22) sharp10Values37.1 sharp10Values36.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_T_23 :
    sharp10Run sharp10StoredK (sharp10Ti 24) (sharp10Ti 23) sharp10Values37.2.1 sharp10Values37.1 = true := by decide +kernel
theorem sharp10_scalar_T_24 :
    sharp10Run sharp10StoredK (sharp10Ti 25) (sharp10Ti 24) sharp10Values37.2.2.1 sharp10Values37.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_25 :
    sharp10Run sharp10StoredK (sharp10Ti 26) (sharp10Ti 25) sharp10Values37.2.2.2 sharp10Values37.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_26 :
    sharp10Run sharp10StoredK (sharp10Ti 27) (sharp10Ti 26) sharp10Values38.1 sharp10Values37.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_T_27 :
    sharp10Run sharp10StoredK (sharp10Ti 28) (sharp10Ti 27) sharp10Values38.2.1 sharp10Values38.1 = true := by decide +kernel
theorem sharp10_scalar_T_28 :
    sharp10Run sharp10StoredK (sharp10Ti 29) (sharp10Ti 28) sharp10Values38.2.2.1 sharp10Values38.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_29 :
    sharp10Run sharp10StoredK (sharp10Ti 30) (sharp10Ti 29) sharp10Values38.2.2.2 sharp10Values38.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_30 :
    sharp10Run sharp10StoredK (sharp10Ti 31) (sharp10Ti 30) sharp10Values39.1 sharp10Values38.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_T_31 :
    sharp10Run sharp10StoredK (sharp10Ti 32) (sharp10Ti 31) sharp10Values39.2.1 sharp10Values39.1 = true := by decide +kernel
theorem sharp10_scalar_T_32 :
    sharp10Run sharp10StoredK (sharp10Ti 33) (sharp10Ti 32) sharp10Values39.2.2.1 sharp10Values39.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_33 :
    sharp10Run sharp10StoredK (sharp10Ti 34) (sharp10Ti 33) sharp10Values39.2.2.2 sharp10Values39.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_34 :
    sharp10Run sharp10StoredK (sharp10Ti 35) (sharp10Ti 34) sharp10Values40.1 sharp10Values39.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_T_35 :
    sharp10Run sharp10StoredK (sharp10Ti 36) (sharp10Ti 35) sharp10Values40.2.1 sharp10Values40.1 = true := by decide +kernel
theorem sharp10_scalar_T_36 :
    sharp10Run sharp10StoredK (sharp10Ti 37) (sharp10Ti 36) sharp10Values40.2.2.1 sharp10Values40.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_37 :
    sharp10Run sharp10StoredK (sharp10Ti 38) (sharp10Ti 37) sharp10Values40.2.2.2 sharp10Values40.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_38 :
    sharp10Run sharp10StoredK (sharp10Ti 39) (sharp10Ti 38) sharp10Values41.1 sharp10Values40.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_T_39 :
    sharp10Run sharp10StoredK (sharp10Ti 40) (sharp10Ti 39) sharp10Values41.2.1 sharp10Values41.1 = true := by decide +kernel
theorem sharp10_scalar_T_40 :
    sharp10Run sharp10StoredK (sharp10Ti 41) (sharp10Ti 40) sharp10Values41.2.2.1 sharp10Values41.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_41 :
    sharp10Run sharp10StoredK (sharp10Ti 42) (sharp10Ti 41) sharp10Values41.2.2.2 sharp10Values41.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_42 :
    sharp10Run sharp10StoredK (sharp10Ti 43) (sharp10Ti 42) sharp10Values42.1 sharp10Values41.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_T_43 :
    sharp10Run sharp10StoredK (sharp10Ti 44) (sharp10Ti 43) sharp10Values42.2.1 sharp10Values42.1 = true := by decide +kernel
theorem sharp10_scalar_T_44 :
    sharp10Run sharp10StoredK (sharp10Ti 45) (sharp10Ti 44) sharp10Values42.2.2.1 sharp10Values42.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_45 :
    sharp10Run sharp10StoredK (sharp10Ti 46) (sharp10Ti 45) sharp10Values42.2.2.2 sharp10Values42.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_46 :
    sharp10Run sharp10StoredK (sharp10Ti 47) (sharp10Ti 46) sharp10Values43.1 sharp10Values42.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_T_47 :
    sharp10Run sharp10StoredK (sharp10Ti 48) (sharp10Ti 47) sharp10Values43.2.1 sharp10Values43.1 = true := by decide +kernel
theorem sharp10_scalar_T_48 :
    sharp10Run sharp10StoredK (sharp10Ti 49) (sharp10Ti 48) sharp10Values43.2.2.1 sharp10Values43.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_49 :
    sharp10Run sharp10StoredK (sharp10Ti 50) (sharp10Ti 49) sharp10Values43.2.2.2 sharp10Values43.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_50 :
    sharp10Run sharp10StoredK (sharp10Ti 51) (sharp10Ti 50) sharp10Values44.1 sharp10Values43.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_T_51 :
    sharp10Run sharp10StoredK (sharp10Ti 52) (sharp10Ti 51) sharp10Values44.2.1 sharp10Values44.1 = true := by decide +kernel
theorem sharp10_scalar_T_52 :
    sharp10Run sharp10StoredK (sharp10Ti 53) (sharp10Ti 52) sharp10Values44.2.2.1 sharp10Values44.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_53 :
    sharp10Run sharp10StoredK (sharp10Ti 54) (sharp10Ti 53) sharp10Values44.2.2.2 sharp10Values44.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_54 :
    sharp10Run sharp10StoredK (sharp10Ti 55) (sharp10Ti 54) sharp10Values45.1 sharp10Values44.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_T_55 :
    sharp10Run sharp10StoredK (sharp10Ti 56) (sharp10Ti 55) sharp10Values45.2.1 sharp10Values45.1 = true := by decide +kernel
theorem sharp10_scalar_T_56 :
    sharp10Run sharp10StoredK (sharp10Ti 57) (sharp10Ti 56) sharp10Values45.2.2.1 sharp10Values45.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_57 :
    sharp10Run sharp10StoredK (sharp10Ti 58) (sharp10Ti 57) sharp10Values45.2.2.2 sharp10Values45.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_58 :
    sharp10Run sharp10StoredK (sharp10Ti 59) (sharp10Ti 58) sharp10Values46.1 sharp10Values45.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_T_59 :
    sharp10Run sharp10StoredK (sharp10Ti 60) (sharp10Ti 59) sharp10Values46.2.1 sharp10Values46.1 = true := by decide +kernel
theorem sharp10_scalar_T_60 :
    sharp10Run sharp10StoredK (sharp10Ti 61) (sharp10Ti 60) sharp10Values46.2.2.1 sharp10Values46.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_61 :
    sharp10Run sharp10StoredK (sharp10Ti 62) (sharp10Ti 61) sharp10Values46.2.2.2 sharp10Values46.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_62 :
    sharp10Run sharp10StoredK (sharp10Ti 63) (sharp10Ti 62) sharp10Values47.1 sharp10Values46.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_T_63 :
    sharp10Run sharp10StoredK (sharp10Ti 64) (sharp10Ti 63) sharp10Values47.2.1 sharp10Values47.1 = true := by decide +kernel
theorem sharp10_scalar_T_64 :
    sharp10Run sharp10StoredK (sharp10Ti 65) (sharp10Ti 64) sharp10Values47.2.2.1 sharp10Values47.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_65 :
    sharp10Run sharp10StoredK (sharp10Ti 66) (sharp10Ti 65) sharp10Values47.2.2.2 sharp10Values47.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_66 :
    sharp10Run sharp10StoredK (sharp10Ti 67) (sharp10Ti 66) sharp10Values48.1 sharp10Values47.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_T_67 :
    sharp10Run sharp10StoredK (sharp10Ti 68) (sharp10Ti 67) sharp10Values48.2.1 sharp10Values48.1 = true := by decide +kernel
theorem sharp10_scalar_T_68 :
    sharp10Run sharp10StoredK (sharp10Ti 69) (sharp10Ti 68) sharp10Values48.2.2.1 sharp10Values48.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_69 :
    sharp10Run sharp10StoredK (sharp10Ti 70) (sharp10Ti 69) sharp10Values48.2.2.2 sharp10Values48.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_70 :
    sharp10Run sharp10StoredK (sharp10Ti 71) (sharp10Ti 70) sharp10Values49.1 sharp10Values48.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_T_71 :
    sharp10Run sharp10StoredK (sharp10Ti 72) (sharp10Ti 71) sharp10Values49.2.1 sharp10Values49.1 = true := by decide +kernel
theorem sharp10_scalar_T_72 :
    sharp10Run sharp10StoredK (sharp10Ti 73) (sharp10Ti 72) sharp10Values49.2.2.1 sharp10Values49.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_73 :
    sharp10Run sharp10StoredK (sharp10Ti 74) (sharp10Ti 73) sharp10Values49.2.2.2 sharp10Values49.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_74 :
    sharp10Run sharp10StoredK (sharp10Ti 75) (sharp10Ti 74) sharp10Values50.1 sharp10Values49.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_T_75 :
    sharp10Run sharp10StoredK (sharp10Ti 76) (sharp10Ti 75) sharp10Values50.2.1 sharp10Values50.1 = true := by decide +kernel
theorem sharp10_scalar_T_76 :
    sharp10Run sharp10StoredK (sharp10Ti 77) (sharp10Ti 76) sharp10Values50.2.2.1 sharp10Values50.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_77 :
    sharp10Run sharp10StoredK (sharp10Ti 78) (sharp10Ti 77) sharp10Values50.2.2.2 sharp10Values50.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_78 :
    sharp10Run sharp10StoredK (sharp10Ti 79) (sharp10Ti 78) sharp10Values51.1 sharp10Values50.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_T_79 :
    sharp10Run sharp10StoredK (sharp10Ti 80) (sharp10Ti 79) sharp10Values51.2.1 sharp10Values51.1 = true := by decide +kernel
theorem sharp10_scalar_T_80 :
    sharp10Run sharp10StoredK (sharp10Ti 81) (sharp10Ti 80) sharp10Values51.2.2.1 sharp10Values51.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_81 :
    sharp10Run sharp10StoredK (sharp10Ti 82) (sharp10Ti 81) sharp10Values51.2.2.2 sharp10Values51.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_82 :
    sharp10Run sharp10StoredK (sharp10Ti 83) (sharp10Ti 82) sharp10Values52.1 sharp10Values51.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_T_83 :
    sharp10Run sharp10StoredK (sharp10Ti 84) (sharp10Ti 83) sharp10Values52.2.1 sharp10Values52.1 = true := by decide +kernel
theorem sharp10_scalar_T_84 :
    sharp10Run sharp10StoredK (sharp10Ti 85) (sharp10Ti 84) sharp10Values52.2.2.1 sharp10Values52.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_85 :
    sharp10Run sharp10StoredK (sharp10Ti 86) (sharp10Ti 85) sharp10Values52.2.2.2 sharp10Values52.2.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_86 :
    sharp10Run sharp10StoredK (sharp10Ti 87) (sharp10Ti 86) sharp10Values53.1 sharp10Values52.2.2.2 = true := by decide +kernel
theorem sharp10_scalar_T_87 :
    sharp10Run sharp10StoredK (sharp10Ti 88) (sharp10Ti 87) sharp10Values53.2.1 sharp10Values53.1 = true := by decide +kernel
theorem sharp10_scalar_T_88 :
    sharp10Run sharp10StoredK (sharp10Ti 89) (sharp10Ti 88) sharp10Values53.2.2.1 sharp10Values53.2.1 = true := by decide +kernel
theorem sharp10_scalar_T_89 :
    sharp10Run sharp10StoredK (sharp10Ti 90) (sharp10Ti 89) sharp10Values53.2.2.2 sharp10Values53.2.2.1 = true := by decide +kernel

end Selection
