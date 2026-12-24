import TOD2_NORM_HARMONIC_ACTUAL_CONSTANT_REST_RANK_ONE_R4
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! The rest normalization is one true linear chart equivalence.
Its inverse retains the time scale and the spatial radial comparison
for the actual selected end. -/
namespace EMClassification
open Set Filter Function
open scoped Topology NNReal
noncomputable section
set_option autoImplicit false

def normOriginalRestRankLinear (m:SpaceModel) : SpaceModel→L[ℝ]SpaceModel :=
  (innerSL ℝ m).smulRight m

def normOriginalRestRankForwardLinear (m:SpaceModel) : SpaceModel→L[ℝ]SpaceModel :=
  ContinuousLinearMap.id ℝ SpaceModel+(normOriginalRestRankLength m+1)⁻¹ • normOriginalRestRankLinear m

def normOriginalRestRankBackwardLinear (m:SpaceModel) : SpaceModel→L[ℝ]SpaceModel :=
  ContinuousLinearMap.id ℝ SpaceModel-(normOriginalRestRankLength m*(normOriginalRestRankLength m+1))⁻¹ •
    normOriginalRestRankLinear m

theorem norm_original_rank_forward_linear_reads_written (m x:SpaceModel) :
    normOriginalRestRankForwardLinear m x=normOriginalRestRankForward m x := rfl

theorem norm_original_rank_backward_linear_reads_written (m x:SpaceModel) :
    normOriginalRestRankBackwardLinear m x=normOriginalRestRankBackward m x := rfl

def normOriginalRestSpatialFrame (m:SpaceModel) : SpaceModel≃L[ℝ]SpaceModel := by
  let A:=normOriginalRestRankForwardLinear m
  let B:=normOriginalRestRankBackwardLinear m
  refine ⟨⟨A.toLinearMap,B,?_,?_⟩,A.continuous,B.continuous⟩
  · intro x
    exact (norm_original_rest_rank_true_both_inverses m x).1
  · intro x
    exact (norm_original_rest_rank_true_both_inverses m x).2

def normOriginalRestPhysicalFrameLinear (a:ℝ) (m:SpaceModel) : (ℝ×SpaceModel)→L[ℝ](ℝ×SpaceModel) :=
  ((a • ContinuousLinearMap.fst ℝ ℝ SpaceModel)-
    (innerSL ℝ m).comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel)).prod
    ((normOriginalRestRankForwardLinear m).comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel))

def normOriginalRestPhysicalFrameInverseLinear (a:ℝ) (m:SpaceModel) : (ℝ×SpaceModel)→L[ℝ](ℝ×SpaceModel) :=
  let B:=(normOriginalRestRankBackwardLinear m).comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel)
  (a⁻¹ • (ContinuousLinearMap.fst ℝ ℝ SpaceModel+(innerSL ℝ m).comp B)).prod B

theorem norm_original_rest_frame_linear_reads_original
    (a:ℝ) (m:SpaceModel) (x:ℝ×SpaceModel) :
    normOriginalRestPhysicalFrameLinear a m x=normOriginalRestTrueConstantMap a m x := rfl

theorem norm_original_rest_frame_inverse_linear_reads_original
    (a:ℝ) (m:SpaceModel) (x:ℝ×SpaceModel) :
    normOriginalRestPhysicalFrameInverseLinear a m x=normOriginalRestTrueConstantInverse a m x := by
  apply Prod.ext
  · change a⁻¹*(x.1+inner ℝ m (normOriginalRestRankBackward m x.2))=
      (x.1+inner ℝ m (normOriginalRestRankBackward m x.2))/a
    ring
  · rfl

def normOriginalRestPhysicalFrame (a:ℝ) (a0:0<a) (m:SpaceModel) :
    (ℝ×SpaceModel)≃L[ℝ](ℝ×SpaceModel) := by
  let A:=normOriginalRestPhysicalFrameLinear a m
  let B:=normOriginalRestPhysicalFrameInverseLinear a m
  refine ⟨⟨A.toLinearMap,B,?_,?_⟩,A.continuous,B.continuous⟩
  · intro x
    change B (A x)=x
    rw [show A x=normOriginalRestTrueConstantMap a m x from rfl,
      norm_original_rest_frame_inverse_linear_reads_original]
    exact (norm_original_actual_rest_constant_left_right a a0 m x).1
  · intro x
    change A (B x)=x
    rw [show B x=normOriginalRestTrueConstantInverse a m x from norm_original_rest_frame_inverse_linear_reads_original a m x]
    exact (norm_original_actual_rest_constant_left_right a a0 m x).2

theorem norm_original_rest_spatial_frame_radius_comparable
    (m:SpaceModel) (x:SpaceModel) :
    1+‖x‖≤(1+‖(normOriginalRestSpatialFrame m).symm.toContinuousLinearMap‖)*
      (1+‖normOriginalRestSpatialFrame m x‖) := by
  let A:=normOriginalRestSpatialFrame m
  have Q : ‖x‖≤‖A.symm.toContinuousLinearMap‖*‖A x‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe,A.symm_apply_apply] using A.symm.toContinuousLinearMap.le_opNorm (A x)
  change 1+‖x‖≤(1+‖A.symm.toContinuousLinearMap‖)*(1+‖A x‖)
  nlinarith only [Q,norm_nonneg A.symm.toContinuousLinearMap,norm_nonneg (A x)]

end
end EMClassification
#print axioms EMClassification.normOriginalRestPhysicalFrame
#print axioms EMClassification.norm_original_rest_spatial_frame_radius_comparable

