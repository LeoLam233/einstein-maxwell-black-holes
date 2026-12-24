import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_WRITTEN_METRIC_NORM_FOUNDATION_R3
import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_WRITTEN_PENCIL_CLOSED_R9

/-! Same actual off-shell Maxwell and corrected Killing forms on the original KN chart. -/
namespace EMClassification.KNConverse
open EMClassification.Tod3.StationaryTransform
noncomputable section
local notation "X" => SpaceTimeModel

def actualKNWrittenEM (P:Parameters) (y:X) : Two :=
  scaleForm (P.charge:ℂ) (actualKNWrittenPencil P.spin y)
def actualKNWrittenCorrected (P:Parameters) (y:X) : Two :=
  scaleForm (-2) (actualKNWrittenPencil P.spin y)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.actualKNWrittenEM
#print axioms EMClassification.KNConverse.actualKNWrittenCorrected
