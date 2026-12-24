import TOD2_NORM_ACTUAL_ORIGINAL_TAIL_JACOBIAN_TRANSITION
import TOD2_NORM_ACTUAL_TAIL_CONNECTED_ORIENTATION
import TOD4_ORIGINAL_DUAL_STATIONARITY_R6
import DOC_ACTUAL_FAR_ORBIT_TAIL_PATH_CONNECTED
import integration_tod3.RestActualSpatialSectionFrame

/-! Pull the original orientation into the one connected raw
stationary tail. A chart-dependent sign is not inferred from F. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open EMClassification.Tod3.RestHarmonic
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_tail_physical_point_mem_outside
    (H:ClassificationInput (M:=M) (S:=S)) (z:SpaceTimeModel)
    (X:H.R<‖(normOriginalTailFrame.symm z).2‖) :
    H.normTailPhysicalPoint z∈H.outside := by
  let a:=normOriginalTailFrame.symm z
  let q:H.FarLabel:=⟨a.2,X⟩
  have P : H.selectedEnd.ι a.2∈H.outside := by
    rw [←H.actualTailCut_val q]
    exact (H.actualTailCut q).val.property
  exact H.outside_stationary a.1 P

theorem norm_actual_det_sign_unit (d:ℝ) (D:d≠0) :
    restMassActualDetOrientation d=1 ∨ restMassActualDetOrientation d= -1 := by
  rcases lt_or_gt_of_ne D with N | P
  · right
    rw [restMassActualDetOrientation,abs_of_neg N,div_neg,div_self D]
  · left
    rw [restMassActualDetOrientation,abs_of_pos P,div_self D]

def ClassificationInput.normTailActualTransferSign
    (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside)
    (p:M) (z:SpaceTimeModel) : ℝ :=
  o.sign p (H.normRealTailChart p z) * restMassActualDetOrientation (H.normTailRealJacobianDet p z)

theorem ClassificationInput.norm_actual_tail_transfer_sign_changes_no_ambient_chart
    (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside)
    (p q:M) (z:SpaceTimeModel) (X:H.R<‖(normOriginalTailFrame.symm z).2‖)
    (hp:H.normTailPhysicalPoint z∈(extChartAt STModel p).source)
    (hq:H.normTailPhysicalPoint z∈(extChartAt STModel q).source) :
    H.normTailActualTransferSign o q z=H.normTailActualTransferSign o p z := by
  let y:=H.normTailPhysicalPoint z
  let e:=extChartAt STModel p
  let f:=extChartAt STModel q
  let d:=orientationTransitionDet p q y
  let a:=o.sign p (e y)
  let b:=o.sign q (f y)
  have D : y∈H.outside := H.norm_actual_tail_physical_point_mem_outside z X
  have A : a=1∨a= -1 := o.sign_unit p _ (e.map_source hp) (by rwa [e.left_inv hp])
  have B : b=1∨b= -1 := o.sign_unit q _ (f.map_source hq) (by rwa [f.left_inv hq])
  have P : 0<a*b*d := o.transitions p q y D hp hq
  have E : b*d=a*|d| :=
    rest_mass_actual_orientation_cocycle_mul_abs B A (by simpa only [mul_comm b a] using P)
  have d0 : d≠0 := actualOrientationTransition_nonzero hp hq
  have E' : b*restMassActualDetOrientation d=a := by
    rw [restMassActualDetOrientation,←mul_div_assoc,E,mul_div_cancel_right₀ _ (abs_ne_zero.mpr d0)]
  unfold ClassificationInput.normTailActualTransferSign
  rw [H.norm_actual_tail_jacobian_det_transition p q z X hp hq,
    rest_mass_actual_det_orientation_product]
  change b*(restMassActualDetOrientation d*restMassActualDetOrientation (H.normTailRealJacobianDet p z)) =
    a*restMassActualDetOrientation (H.normTailRealJacobianDet p z)
  rw [←mul_assoc,E']

theorem ClassificationInput.norm_actual_tail_transfer_sign_unit
    (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside)
    (p:M) (z:SpaceTimeModel) (X:H.R<‖(normOriginalTailFrame.symm z).2‖)
    (F:H.TailFloor (normOriginalTailFrame.symm z).2)
    (hp:H.normTailPhysicalPoint z∈(extChartAt STModel p).source) :
    H.normTailActualTransferSign o p z=1∨H.normTailActualTransferSign o p z= -1 := by
  let y:=H.normTailPhysicalPoint z
  let e:=extChartAt STModel p
  have dy : y∈H.outside := H.norm_actual_tail_physical_point_mem_outside z X
  have E : H.normRealTailChart p z=e y := rfl
  have A := o.sign_unit p (e y) (e.map_source hp) (by rwa [e.left_inv hp])
  have B : H.normTailRealJacobianDet p z≠0 := by
    unfold ClassificationInput.normTailRealJacobianDet
    rw [actualOrientationJacobian_matrix_eq_flux]
    exact H.norm_real_tailChart_matrix_nonsingular p z X F hp
  have C := norm_actual_det_sign_unit _ B
  unfold ClassificationInput.normTailActualTransferSign
  rw [E]
  rcases A with A|A <;> rcases C with C|C <;> simp [A,C]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_tail_physical_point_mem_outside
#print axioms EMClassification.ClassificationInput.norm_actual_tail_transfer_sign_changes_no_ambient_chart
#print axioms EMClassification.ClassificationInput.norm_actual_tail_transfer_sign_unit
