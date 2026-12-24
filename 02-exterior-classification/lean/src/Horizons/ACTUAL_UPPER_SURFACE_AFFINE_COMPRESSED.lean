import TOD6_ACTUAL_HORIZON_UPPER_SURFACE_ZERO_SECOND_R4
import TOD6_HORIZON_AFFINE_BOX_COMPRESSED_SCREEN

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Read the genuine common physical box after reparameterizing the
target surface by the same future-timelike affine graph coordinates. -/
theorem horizon_actual_upper_surface_affine_compressed
    {G : Cov2} {O : Set SpaceTimeModel} {z z' : SpaceTimeModel}
    (A : ActualChartIVP G O z) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (U V K' U' V' : SpaceTimeModel) (x : SpaceModel) :
    let P := horizonScreenParameterCLM 0 U V
    let P' := horizonScreenParameterCLM K' U' V'
    let W := fun y => A.exp (z,P' y)
    let j := fun y => A.exp (z,P y)
    let W' := fun y => L.symm (W y-z')
    let G' := nullFluxBoxMetric G z' L
    let R := horizonScreenCompression 0
    (z,P x) ∈ A.domain → (z,P' x) ∈ A.domain →
    (∀ a b, immersionMetric G W x a b = immersionMetric G j x a b) →
    ∀ a b, immersionMetric G' W' x a b = immersionMetric G j (R x) (R a) (R b) := by
  dsimp only
  intro hD hD' hEq
  let P := horizonScreenParameterCLM 0 U V
  let P' := horizonScreenParameterCLM K' U' V'
  let W := fun y => A.exp (z,P' y)
  let R := horizonScreenCompression 0
  have hW := (horizon_true_exp_parameter_c2 A P' hD').differentiableAt (by decide)
  have hSame : P (R x) = P x := by
    dsimp [P,R]
    rw [horizon_screen_parameter_after_compression,horizonScreenParameterCLM_read]
    simp only [smul_zero,zero_add]
  have hDR : (z,P (R x)) ∈ A.domain := by rwa [hSame]
  have hj := (horizon_true_exp_parameter_c2 A P hDR).differentiableAt (by decide)
  exact horizon_affine_box_compressed_screen A L U V W x hW hj hEq

end
end EMClassification
#print axioms EMClassification.horizon_actual_upper_surface_affine_compressed