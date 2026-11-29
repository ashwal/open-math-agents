import RootReverse
import RepairedEquivalence
import Prior42326
import Prior47262

/-! The repaired canonical triangle statement is equivalent to Erdős 101. -/
theorem OMA.HigherFocus.repaired_H2_iff_Erdos101 :
    OMA.R_Erdos101_erdos_101_R4_H2_R1_H2_R1.H2 ↔ (type_of% @Erdos101.erdos_101) := by
  refine ⟨fun h => ?_, OMA.HigherFocus.erdos101_implies_patched_H2⟩
  exact OMA.R_Erdos101_erdos_101_R4.main OMA.from42326
    (OMA.R_Erdos101_erdos_101_R4_H2_R1.main OMA.from47262
      (OMA.HigherFocus.repaired_H2_iff_parent.mp h))

#print axioms OMA.HigherFocus.repaired_H2_iff_Erdos101
