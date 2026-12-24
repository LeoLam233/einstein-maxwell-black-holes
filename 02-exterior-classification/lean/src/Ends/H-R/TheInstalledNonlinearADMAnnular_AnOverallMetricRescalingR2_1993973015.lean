import C30RTod5TheActualCorotatingScaledFramePaysTheSameTwoNativeRelativeAnnularDriftPricesR3
import C30RTod5RealAnnularCutoffUsesTheSameStationaryTransitionAndActualShiftR3

namespace EMClassification.C30RSeatEnds
open Set Function Filter Metric Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

private def tri (c:ℝ)(w:Ix3→ℝ)(B:Matrix Ix3 Ix3 ℝ):Matrix Ix4 Ix4 ℝ:=
  fun i j=>Fin.cases (Fin.cases c (fun _=>0) j) (fun k=>Fin.cases (w k) (B k) j) i

private theorem tri_mul (c d:ℝ)(w v:Ix3→ℝ)(B A:Matrix Ix3 Ix3 ℝ):
    tri c w B*tri d v A=tri (c*d) (d • w+B.mulVec v) (B*A):=by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [tri,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.mulVec,dotProduct,mul_comm]
private theorem blk_mul (c d:ℝ)(B A:Matrix Ix3 Ix3 ℝ):
    c30rTod5ActualTimeSpatialBlock c B*c30rTod5ActualTimeSpatialBlock d A=
      c30rTod5ActualTimeSpatialBlock (c*d) (B*A):=by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [c30rTod5ActualTimeSpatialBlock,Matrix.mul_apply,Fin.sum_univ_succ]
private theorem blk_tr (c:ℝ)(B:Matrix Ix3 Ix3 ℝ):
    (c30rTod5ActualTimeSpatialBlock c B).transpose=c30rTod5ActualTimeSpatialBlock c B.transpose:=by
  ext i j;cases i using Fin.cases <;>cases j using Fin.cases <;>rfl
private theorem shear_tri (v:Ix3→ℝ):actualFillingADMShear v 1=tri 1 v 1:=by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [actualFillingADMShear,actualRankA,rankTerm_slot,actualFillingADMTimeCovector,
      actualFillingADMSpatialShift,tri,Matrix.one_apply,Ne.symm (Fin.succ_ne_zero _)]

/-- Pointwise covariance in every foliated coframe.  Multiplying all four
columns by the same reciprocal scale is allowed.  An angular component of
the new time column is carried by the affine law for the physical shift;
no smallness or uniform bound on the coframe is imposed. -/
theorem the_full_nonlinear_ADM_cutoff_of_the_actual_two_physical_rim_tensors_is_exactly_the_cutoff_in_the_same_scaled_foliated_chart
    (G M J:Matrix Ix4 Ix4 ℝ)(c χ:ℝ)(c0:c≠0)
    (gu:IsUnit G.det)(mu:IsUnit M.det)(ju:IsUnit J.det)
    (gt:(G⁻¹) 0 0<0)(mt:(M⁻¹) 0 0<0)
    (jt:J 0 0=c)(jx:∀i:Ix3,J 0 i.succ=0):
    c30rTod5GenuineNativeTemporalCutoff (J.transpose*G*J) (J.transpose*M*J) χ=
      J.transpose*c30rTod5GenuineNativeTemporalCutoff G M χ*J:=by
  let A:=J.transpose*G*J
  let N:=J.transpose*M*J
  let B:Matrix Ix3 Ix3 ℝ:=fun i j=>J i.succ j.succ
  let w:Ix3→ℝ:=fun i=>J i.succ 0
  let L:=c30rTod5NativeTemporalEndpointMixedSquaredLapse
  let h:=c30rTod5NativeTemporalEndpointMixedGram
  let Z:=c30rTod5NativeTemporalEndpointMixedShift
  have unitD (V:Matrix Ix4 Ix4 ℝ)(u:IsUnit V.det):IsUnit (J.transpose*V*J).det:=by
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose];exact (ju.mul u).mul ju
  obtain ⟨gl,gh,gz⟩:=c30rTod5_the_genuine_triangular_end_frame_transports_its_three_actual_ADM_slots
    G A J c c0 gu (unitD G gu) ju rfl jt jx gt
  obtain ⟨ml,mh,mz⟩:=c30rTod5_the_genuine_triangular_end_frame_transports_its_three_actual_ADM_slots
    M N J c c0 mu (unitD M mu) ju rfl jt jx mt
  change B.mulVec (actualFillingReadOriginalADMShift A)=w+c • actualFillingReadOriginalADMShift G at gz
  change B.mulVec (actualFillingReadOriginalADMShift N)=w+c • actualFillingReadOriginalADMShift M at mz
  have l:L A N χ=c^2*L G M χ:=by
    dsimp only [L,c30rTod5NativeTemporalEndpointMixedSquaredLapse];rw [gl,ml];ring
  have v:h A N χ=B.transpose*h G M χ*B:=by
    change actualFillingAdaptedSpatialMetric A=B.transpose*actualFillingAdaptedSpatialMetric G*B at gh
    change actualFillingAdaptedSpatialMetric N=B.transpose*actualFillingAdaptedSpatialMetric M*B at mh
    dsimp only [h,c30rTod5NativeTemporalEndpointMixedGram];rw [gh,mh]
    simp only [Matrix.mul_add,Matrix.add_mul,mul_smul_comm,smul_mul_assoc]
  have z:B.mulVec (Z A N χ)=w+c • Z G M χ:=by
    change B.mulVec ((1-χ) • actualFillingReadOriginalADMShift A+χ • actualFillingReadOriginalADMShift N)=_
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,gz,mz]
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Z,c30rTod5NativeTemporalEndpointMixedShift]
    ring
  let bd:=c30rTod5ActualTimeSpatialBlock c B
  let S:=c30rTod5ActualTimeSpatialBlock (-L G M χ) (h G M χ)
  have trueJ:J=tri c w B:=by
    ext i j;cases i using Fin.cases <;>cases j using Fin.cases
    · exact jt
    · exact jx _
    · rfl
    · rfl
  have block:c30rTod5ActualTimeSpatialBlock (-L A N χ) (h A N χ)=bd.transpose*S*bd:=by
    rw [l,v];dsimp only [bd,S];rw [blk_tr,blk_mul,blk_mul];congr 1;ring
  have comm:bd*actualFillingADMShear (Z A N χ) 1=actualFillingADMShear (Z G M χ) 1*J:=by
    rw [shear_tri,shear_tri,trueJ]
    change tri c 0 B*tri 1 (Z A N χ) 1=tri 1 (Z G M χ) 1*tri c w B
    rw [tri_mul,tri_mul,z];simp [add_comm]
  change 1 • ((actualFillingADMShear (Z A N χ) 1).transpose*(c30rTod5ActualTimeSpatialBlock (-L A N χ) (h A N χ))*actualFillingADMShear (Z A N χ) 1)=
    J.transpose*(1 • ((actualFillingADMShear (Z G M χ) 1).transpose*S*actualFillingADMShear (Z G M χ) 1))*J
  rw [one_smul,one_smul,block]
  calc
    _=(bd*actualFillingADMShear (Z A N χ) 1).transpose*S*(bd*actualFillingADMShear (Z A N χ) 1):=by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    _=(actualFillingADMShear (Z G M χ) 1*J).transpose*S*(actualFillingADMShear (Z G M χ) 1*J):=by rw [comm]
    _=_:=by simp only [Matrix.transpose_mul,Matrix.mul_assoc]

#print axioms the_full_nonlinear_ADM_cutoff_of_the_actual_two_physical_rim_tensors_is_exactly_the_cutoff_in_the_same_scaled_foliated_chart
end
end EMClassification.C30RSeatEnds
