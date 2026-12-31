import Cert8Reuse

/-! All 31 scalar comparisons at the first angular node. -/
namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option exponentiation.threshold 2048

theorem cert8_first_column_check_part_00 :
    cert8Reuse cert8Stored ⟨0,by decide⟩ ⟨0,by decide⟩ = true ∧
    cert8Reuse cert8Stored ⟨1,by decide⟩ ⟨0,by decide⟩ = true ∧
    cert8Reuse cert8Stored ⟨2,by decide⟩ ⟨0,by decide⟩ = true ∧
    cert8Reuse cert8Stored ⟨3,by decide⟩ ⟨0,by decide⟩ = true ∧
    True := by decide +kernel

theorem cert8_first_column_check_part_04 :
    cert8Reuse cert8Stored ⟨4,by decide⟩ ⟨0,by decide⟩ = true ∧
    cert8Reuse cert8Stored ⟨5,by decide⟩ ⟨0,by decide⟩ = true ∧
    cert8Reuse cert8Stored ⟨6,by decide⟩ ⟨0,by decide⟩ = true ∧
    cert8Reuse cert8Stored ⟨7,by decide⟩ ⟨0,by decide⟩ = true ∧
    True := by decide +kernel

theorem cert8_first_column_check_part_08 :
    cert8Reuse cert8Stored ⟨8,by decide⟩ ⟨0,by decide⟩ = true ∧
    cert8Reuse cert8Stored ⟨9,by decide⟩ ⟨0,by decide⟩ = true ∧
    cert8Reuse cert8Stored ⟨10,by decide⟩ ⟨0,by decide⟩ = true ∧
    cert8Reuse cert8Stored ⟨11,by decide⟩ ⟨0,by decide⟩ = true ∧
    True := by decide +kernel

theorem cert8_first_column_check_part_12 :
    cert8Reuse cert8Stored ⟨12,by decide⟩ ⟨0,by decide⟩ = true ∧
    cert8Reuse cert8Stored ⟨13,by decide⟩ ⟨0,by decide⟩ = true ∧
    cert8Reuse cert8Stored ⟨14,by decide⟩ ⟨0,by decide⟩ = true ∧
    cert8Reuse cert8Stored ⟨15,by decide⟩ ⟨0,by decide⟩ = true ∧
    True := by decide +kernel

theorem cert8_first_column_check_part_16 :
    cert8Reuse cert8Stored ⟨16,by decide⟩ ⟨0,by decide⟩ = true ∧
    cert8Reuse cert8Stored ⟨17,by decide⟩ ⟨0,by decide⟩ = true ∧
    cert8Reuse cert8Stored ⟨18,by decide⟩ ⟨0,by decide⟩ = true ∧
    cert8Reuse cert8Stored ⟨19,by decide⟩ ⟨0,by decide⟩ = true ∧
    True := by decide +kernel

theorem cert8_first_column_check_part_20 :
    cert8Reuse cert8Stored ⟨20,by decide⟩ ⟨0,by decide⟩ = true ∧
    cert8Reuse cert8Stored ⟨21,by decide⟩ ⟨0,by decide⟩ = true ∧
    cert8Reuse cert8Stored ⟨22,by decide⟩ ⟨0,by decide⟩ = true ∧
    cert8Reuse cert8Stored ⟨23,by decide⟩ ⟨0,by decide⟩ = true ∧
    True := by decide +kernel

theorem cert8_first_column_check_part_24 :
    cert8Reuse cert8Stored ⟨24,by decide⟩ ⟨0,by decide⟩ = true ∧
    cert8Reuse cert8Stored ⟨25,by decide⟩ ⟨0,by decide⟩ = true ∧
    cert8Reuse cert8Stored ⟨26,by decide⟩ ⟨0,by decide⟩ = true ∧
    cert8Reuse cert8Stored ⟨27,by decide⟩ ⟨0,by decide⟩ = true ∧
    True := by decide +kernel

theorem cert8_first_column_check_part_28 :
    cert8Reuse cert8Stored ⟨28,by decide⟩ ⟨0,by decide⟩ = true ∧
    cert8Reuse cert8Stored ⟨29,by decide⟩ ⟨0,by decide⟩ = true ∧
    cert8Reuse cert8Stored ⟨30,by decide⟩ ⟨0,by decide⟩ = true ∧
    True := by decide +kernel

theorem cert8_first_column_check :
    ∀ i : Fin 31, cert8Reuse cert8Stored i ⟨0,by decide⟩ = true := by
  intro i
  obtain ⟨i,hi⟩ := i
  interval_cases i
  · exact cert8_first_column_check_part_00.1
  · exact cert8_first_column_check_part_00.2.1
  · exact cert8_first_column_check_part_00.2.2.1
  · exact cert8_first_column_check_part_00.2.2.2.1
  · exact cert8_first_column_check_part_04.1
  · exact cert8_first_column_check_part_04.2.1
  · exact cert8_first_column_check_part_04.2.2.1
  · exact cert8_first_column_check_part_04.2.2.2.1
  · exact cert8_first_column_check_part_08.1
  · exact cert8_first_column_check_part_08.2.1
  · exact cert8_first_column_check_part_08.2.2.1
  · exact cert8_first_column_check_part_08.2.2.2.1
  · exact cert8_first_column_check_part_12.1
  · exact cert8_first_column_check_part_12.2.1
  · exact cert8_first_column_check_part_12.2.2.1
  · exact cert8_first_column_check_part_12.2.2.2.1
  · exact cert8_first_column_check_part_16.1
  · exact cert8_first_column_check_part_16.2.1
  · exact cert8_first_column_check_part_16.2.2.1
  · exact cert8_first_column_check_part_16.2.2.2.1
  · exact cert8_first_column_check_part_20.1
  · exact cert8_first_column_check_part_20.2.1
  · exact cert8_first_column_check_part_20.2.2.1
  · exact cert8_first_column_check_part_20.2.2.2.1
  · exact cert8_first_column_check_part_24.1
  · exact cert8_first_column_check_part_24.2.1
  · exact cert8_first_column_check_part_24.2.2.1
  · exact cert8_first_column_check_part_24.2.2.2.1
  · exact cert8_first_column_check_part_28.1
  · exact cert8_first_column_check_part_28.2.1
  · exact cert8_first_column_check_part_28.2.2.1

end Selection
