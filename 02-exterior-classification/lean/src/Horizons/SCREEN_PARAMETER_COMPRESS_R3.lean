import TOD6_HORIZON_EXP_SCREEN_PARAMETER_CLM_R3
import TOD6_HORIZON_SCREEN_COMPRESSION

open Set Filter Function
namespace EMClassification
noncomputable section

/-- Application of the exact compression to the physical screen
coordinate CLM agrees with multiplying only the actual null
coefficient. -/
theorem horizon_screen_parameter_after_compression
    (c : ℝ) (K U V : SpaceTimeModel) (x : SpaceModel) :
    horizonScreenParameterCLM K U V (horizonScreenCompression c x) =
      (c*x 0) • K + x 1 • U + x 2 • V := by
  rw [horizonScreenParameterCLM_read]
  have h0 : horizonScreenCompression c x 0 = c*x 0 := by
    change x 0+(c-1)*(x 0*(1:ℝ)) = _
    ring
  have h1 : horizonScreenCompression c x 1 = x 1 := by
    change x 1+(c-1)*(x 0*(0:ℝ)) = _
    ring
  have h2 : horizonScreenCompression c x 2 = x 2 := by
    change x 2+(c-1)*(x 0*(0:ℝ)) = _
    ring
  rw [h0,h1,h2]

end
end EMClassification
#print axioms EMClassification.horizon_screen_parameter_after_compression

