import C30RTod5TheActualPowerGraphCurvatureAndPressureKeepTheirLiteralSignsInTheSameScaledPhysicalChartR2
import C30RTod5TheActualFixedComparisonHeightHasOneContinuousPhysicalAngleR3
import NULL_AREA_STATIONARY_CONNECTION_MAP_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped ContDiff Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

private theorem c30rTod5_old_fluxTransferMatrix_one :
    fluxTransferMatrix (ContinuousLinearMap.id ℝ SpaceTimeModel)=1:=by
  ext i j
  rw [fluxTransferMatrix_apply]
  change (if i=j then (1:ℝ) else 0)=(1:Matrix Ix4 Ix4 ℝ) i j
  rw [Matrix.one_apply]

private theorem c30rTod5_old_fluxTransferMatrix_cancel
    (L : SpaceTimeModel≃L[ℝ]SpaceTimeModel) :
    let J:=fluxTransferMatrix L.toContinuousLinearMap
    let K:=fluxTransferMatrix L.symm.toContinuousLinearMap
    J*K=1 ∧ K*J=1:=by
  have A:L.toContinuousLinearMap.comp L.symm.toContinuousLinearMap=
      ContinuousLinearMap.id ℝ SpaceTimeModel:=by
    apply ContinuousLinearMap.ext
    intro v
    exact L.apply_symm_apply v
  have B:L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap=
      ContinuousLinearMap.id ℝ SpaceTimeModel:=by
    apply ContinuousLinearMap.ext
    intro v
    exact L.symm_apply_apply v
  intro J K
  constructor
  · change fluxTransferMatrix L.toContinuousLinearMap * fluxTransferMatrix L.symm.toContinuousLinearMap=1
    rw [←fluxTransferMatrix_comp,A,c30rTod5_old_fluxTransferMatrix_one]
  · change fluxTransferMatrix L.symm.toContinuousLinearMap * fluxTransferMatrix L.toContinuousLinearMap=1
    rw [←fluxTransferMatrix_comp,B,c30rTod5_old_fluxTransferMatrix_one]

private theorem c30rTod5_old_fluxTransferMatrix_column
    (L:SpaceTimeModel→L[ℝ]SpaceTimeModel)(v:SpaceTimeModel)(i:Ix4):
    L v i=(fluxTransferMatrix L).mulVec (fun j=>v j) i:=by
  change (axisRead i) (L v)=_
  conv_lhs => rw [←sum_smul_eAxis v,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul,Matrix.mulVec,dotProduct,
    fluxTransferMatrix_apply,mul_comm]
  rfl

theorem c30rTod5_the_same_rescaled_metric_pullback_pays_its_own_written_inverse_in_the_true_chart_transition
    (G H:Cov2)(F:SpaceTimeModel→SpaceTimeModel)(w:SpaceTimeModel)(a:ℝ)
    (ap:0<a)(hg:IsUnit (G (F w)).det)
    (L:SpaceTimeModel≃L[ℝ]SpaceTimeModel)(eq:L.toContinuousLinearMap=fderiv ℝ F w)
    (read:∀u v,chartB G (F w) (fderiv ℝ F w u) (fderiv ℝ F w v)=
      a^2*chartB H w u v):
    let J:=fluxTransferMatrix L.toContinuousLinearMap
    let K:=fluxTransferMatrix L.symm.toContinuousLinearMap
    (H w)⁻¹=a^2 • (K*(G (F w))⁻¹*K.transpose):=by
  intro J K
  obtain ⟨JK,KJ⟩:=c30rTod5_old_fluxTransferMatrix_cancel L
  change J*K=1 at JK
  change K*J=1 at KJ
  have mt:J.transpose*G (F w)*J=a^2 • H w:=by
    ext i j
    rw [show J=fluxTransferMatrix L.toContinuousLinearMap from rfl,fluxTransferMatrix_pair]
    simp only [eq,read,Matrix.smul_apply,smul_eq_mul,chartB_axes]
  have hu:(a^2:ℝ)≠0:=(sq_pos_of_pos ap).ne'
  have hh:H w=(a^2)⁻¹ • (J.transpose*G (F w)*J):=by
    rw [mt,smul_smul,inv_mul_cancel₀ hu,one_smul]
  have invEq:(H w)*(a^2 • (K*(G (F w))⁻¹*K.transpose))=1:=by
    rw [hh,Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hu,one_smul]
    calc
      _=J.transpose*G (F w)*(J*K)*(G (F w))⁻¹*K.transpose:=by noncomm_ring
      _=J.transpose*(G (F w)*(G (F w))⁻¹)*K.transpose:=by rw [JK,mul_one];noncomm_ring
      _=J.transpose*K.transpose:=by rw [Matrix.mul_nonsing_inv _ hg,mul_one]
      _=1:=by rw [←Matrix.transpose_mul,KJ,Matrix.transpose_one]
  exact Matrix.inv_eq_right_inv invEq

/-- The actual graph-defining covector is the differential of the
same physical height in both rooms. Its positive defining-function
scale is paid by the original clock equality, not an independent
coframe or an introduced normal field. -/
theorem c30rTod5_the_original_defining_function_germ_gives_the_full_four_coordinate_conormal_transport
    (F:SpaceTimeModel→SpaceTimeModel)(x:SpaceTimeModel)
    (u v:SpaceTimeModel→ℝ)(c d:ℝ)
    (du:DifferentiableAt ℝ u (F x))(vD:DifferentiableAt ℝ v x)(df:DifferentiableAt ℝ F x)
    (id₀:v=ᶠ[𝓝 x]fun y=>c*u (F y)+d):
    graphActualClockCovector v x=
      c • (fluxTransferMatrix (fderiv ℝ F x)).transpose.mulVec (graphActualClockCovector u (F x)):=by
  let η:=graphActualClockCovector u (F x)
  have diff:=(((du.hasFDerivAt.comp x df.hasFDerivAt).const_mul c).add_const d).fderiv
  funext i
  change fderiv ℝ v x (eAxis i)=_
  change fderiv ℝ (fun y=>c*u (F y)+d) x = _ at diff
  rw [id₀.fderiv_eq,diff]
  change c*(fderiv ℝ u (F x)) (fderiv ℝ F x (eAxis i))=_
  let M:=fderiv ℝ F x (eAxis i)
  change c*(fderiv ℝ u (F x)) M=
    c* (fluxTransferMatrix (fderiv ℝ F x)).transpose.mulVec η i
  congr 1
  conv_lhs => rw [←sum_smul_eAxis M,map_sum]
  simp only [map_smul,smul_eq_mul,Matrix.mulVec,dotProduct,Matrix.transpose_apply,fluxTransferMatrix_apply]
  rfl

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_rescaled_metric_pullback_pays_its_own_written_inverse_in_the_true_chart_transition
#print axioms EMClassification.Tod4.c30rTod5_the_original_defining_function_germ_gives_the_full_four_coordinate_conormal_transport
