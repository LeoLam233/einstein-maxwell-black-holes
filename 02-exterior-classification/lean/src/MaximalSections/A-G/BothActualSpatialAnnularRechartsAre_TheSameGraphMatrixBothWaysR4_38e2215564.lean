import C30RTod5TheGenuineHarmonicCartesianReadingOfOnePhysicalRoomTransportsAllSixteenSlotsToTheActualNativeChartOfTheSameSolvedFillingR4

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SpinClifford
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

variable {X:Type*}[TopologicalSpace X]

/-- The two true open physical chart changes are inverse as germs,
so their written spatial matrices and their stationary four-frame
blocks are genuine inverses. In particular the Cartesian transpose
relation follows from the original polar tensor relation, not from
an independently chosen weak form. -/
theorem c30rTod5_the_true_cartesian_and_native_chart_changes_have_mutually_inverse_spatial_and_stationary_four_columns
    (e f:OpenPartialHomeomorph X SpaceModel)(x:X)(xe:x∈e.source)(xf:x∈f.source):
    let forward:=e∘f.symm
    let reverse:=f∘e.symm
    DifferentiableAt ℝ forward (f x)→DifferentiableAt ℝ reverse (e x)→
    let J:=actualSpatialTransferMatrix (fderiv ℝ forward (f x))
    let K:=actualSpatialTransferMatrix (fderiv ℝ reverse (e x))
    J*K=1 ∧ K*J=1 ∧ IsUnit K.det ∧
    ∀G H:Matrix Ix4 Ix4 ℝ,
      H=(actualFillingStationaryBlock J).transpose*G*actualFillingStationaryBlock J→
      G=(actualFillingStationaryBlock K).transpose*H*actualFillingStationaryBlock K:=by
  intro forward reverse df dr J K
  have fval:forward (f x)=e x:=congrArg e (f.left_inv xf)
  have rval:reverse (e x)=f x:=congrArg f (e.left_inv xe)
  have near (a b:OpenPartialHomeomorph X SpaceModel)(ha:x∈a.source)(hb:x∈b.source):
      (a∘b.symm)∘(b∘a.symm)=ᶠ[𝓝 (a x)] id:=by
    let O:=a.target ∩ a.symm ⁻¹' b.source
    have Oo:IsOpen O:=a.continuousOn_symm.isOpen_inter_preimage a.open_target b.open_source
    have ax:a x∈O:=⟨a.map_source ha,by change a.symm (a x)∈b.source;rw [a.left_inv ha];exact hb⟩
    filter_upwards [Oo.eventually_mem ax] with y hy
    change a (b.symm (b (a.symm y)))=y
    rw [b.left_inv (show a.symm y∈b.source from hy.2),a.right_inv hy.1]
  have U:actualSpatialTransferMatrix (ContinuousLinearMap.id ℝ SpaceModel)=1:=by
    ext i j
    rw [actual_spatial_transfer_axis,ContinuousLinearMap.id_apply]
    simp [Matrix.one_apply,endUnitAxis,eq_comm]
  have JR:J*K=1:=by
    have a:HasFDerivAt forward (fderiv ℝ forward (f x)) (reverse (e x)):=rval.symm ▸ df.hasFDerivAt
    have c:=(a.comp (e x) dr.hasFDerivAt).fderiv
    have d:fderiv ℝ (forward∘reverse) (e x)=fderiv ℝ (id:SpaceModel→SpaceModel) (e x):=
      (near e f xe xf).fderiv_eq
    have I:fderiv ℝ (id:SpaceModel→SpaceModel) (e x)=ContinuousLinearMap.id ℝ SpaceModel:=by simp
    rw [c,I] at d
    rw [←c30rTod5_actual_cartesian_transfer_matrices_compose_on_the_same_spatial_frames,d,U]
  have RJ:K*J=1:=by
    have a:HasFDerivAt reverse (fderiv ℝ reverse (e x)) (forward (f x)):=fval.symm ▸ dr.hasFDerivAt
    have c:=(a.comp (f x) df.hasFDerivAt).fderiv
    have d:fderiv ℝ (reverse∘forward) (f x)=fderiv ℝ (id:SpaceModel→SpaceModel) (f x):=
      (near f e xf xe).fderiv_eq
    have I:fderiv ℝ (id:SpaceModel→SpaceModel) (f x)=ContinuousLinearMap.id ℝ SpaceModel:=by simp
    rw [c,I] at d
    rw [←c30rTod5_actual_cartesian_transfer_matrices_compose_on_the_same_spatial_frames,d,U]
  have ku:IsUnit K.det:=by
    have q:=congrArg Matrix.det JR
    rw [Matrix.det_mul,Matrix.det_one] at q
    apply isUnit_iff_ne_zero.mpr
    intro zero
    rw [zero,mul_zero] at q
    exact zero_ne_one q
  refine ⟨JR,RJ,ku,?_⟩
  intro G H h
  let A:=actualFillingStationaryBlock J
  let B:=actualFillingStationaryBlock K
  have ab:A*B=1:=by
    rw [actualFilling_stationary_block_product,JR,actualFilling_stationary_block_one]
  rw [h]
  change G=B.transpose*(A.transpose*G*A)*B
  rw [show B.transpose*(A.transpose*G*A)*B=(A*B).transpose*G*(A*B) by
    rw [Matrix.transpose_mul];noncomm_ring,ab,Matrix.transpose_one,one_mul,mul_one]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_cartesian_and_native_chart_changes_have_mutually_inverse_spatial_and_stationary_four_columns
