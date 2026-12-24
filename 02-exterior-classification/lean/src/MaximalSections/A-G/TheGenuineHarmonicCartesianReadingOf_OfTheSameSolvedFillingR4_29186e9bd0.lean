import C30RTod5TheSamePhysicalDoublePaysItsEntireFourDimensionalNativeCocycleAtEveryActualTimeAndOriginalSpatialOverlapR3
import C30RTod5ARealCartesianStationaryRechartPaysTheExactWeakScalarOfItsSameOldGraphAndItsOwnReferenceGramR4

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SpinClifford Tod3.StationaryTransform Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

theorem c30rTod5_actual_cartesian_transfer_matrices_compose_on_the_same_spatial_frames
    (A B:SpaceModel→L[ℝ]SpaceModel):
    actualSpatialTransferMatrix (A.comp B)=actualSpatialTransferMatrix A*actualSpatialTransferMatrix B:=by
  ext j i
  rw [Matrix.mul_apply]
  simp only [actual_spatial_transfer_axis]
  change A (B (endUnitAxis i)) j=∑k:Ix3,A (endUnitAxis k) j*B (endUnitAxis i) k
  change (EuclideanSpace.proj j) (A (B (endUnitAxis i)))=_
  conv_lhs => rw [←sum_smul_endUnitAxis (B (endUnitAxis i))]
  simp only [map_sum,map_smul,smul_eq_mul]
  change (∑k:Ix3,B (endUnitAxis i) k * A (endUnitAxis k) j)=_
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm (B (endUnitAxis i) k) (A (endUnitAxis k) j)

variable {K I J:Type*}[TopologicalSpace K]{d:K→ℝ}
set_option maxHeartbeats 0 in
/-- The AF Cartesian room need not be in the atlas of the solved
double. Reading it in one actual physical home is enough to pay its
full metric and derivative relative to every actual solver chart at
that same point. No exterior metric extension or added graph is used. -/
theorem c30rTod5_a_literal_native_cartesian_metric_reading_in_one_actual_room_pays_all_actual_solver_homes_at_the_same_event
    (C:ActualPhysicalDoubleChartCover d I SpaceModel)(S:Set ℝ)
    (W:ActualSignedGenuineSharpPhysicalPieces (J:=J) C S)(a:ℝ)(aS:a∈S)
    (e:OpenPartialHomeomorph (ActualFillingDouble d) SpaceModel)
    (i j:I)(x:ActualFillingDouble d)(xi:x∈(C.chart i).source)(xj:x∈(C.chart j).source)(xe:x∈e.source)
    (G:Matrix Ix4 Ix4 ℝ)
    (P:SpaceModel→SpaceModel)(dp:DifferentiableAt ℝ P (C.chart i x))
    (read: e∘(C.chart i).symm=ᶠ[𝓝 (C.chart i x)] P)
    (M:W.actualTensor a i (C.chart i x)=
      (actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ P (C.chart i x)))).transpose*G*
      actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ P (C.chart i x)))):
    let f:=e∘(C.chart j).symm
    let Q:=actualSpatialTransferMatrix (fderiv ℝ f (C.chart j x))
    DifferentiableAt ℝ f (C.chart j x) ∧ f (C.chart j x)=e x ∧ IsUnit Q.det ∧
      W.actualTensor a j (C.chart j x)=
        (actualFillingStationaryBlock Q).transpose*G*actualFillingStationaryBlock Q:=by
  intro f Q
  let g:=C.trueTransition j i
  have xg:=C.true_transition_reads_the_same_point j i x xj xi
  have dg:DifferentiableAt ℝ g (C.chart j x):=
    ((C.true_transition_smooth j i).contDiffAt
      ((C.true_transition_domain_open j i).mem_nhds xg.1)).differentiableAt (by simp)
  have dfg:DifferentiableAt ℝ (P∘g) (C.chart j x):=
    (show DifferentiableAt ℝ P (g (C.chart j x)) by rw [show g (C.chart j x)=_ from xg.2];exact dp).comp _ dg
  have same:f=ᶠ[𝓝 (C.chart j x)] P∘g:=by
    have near:∀ᶠ z in 𝓝 (C.chart j x),z∈C.trueTransitionDomain j i:=
      (C.true_transition_domain_open j i).eventually_mem xg.1
    have move:∀ᶠ z in 𝓝 (C.chart j x),(e∘(C.chart i).symm) (g z)=P (g z):=
      (show ContinuousAt g (C.chart j x) from dg.continuousAt).eventually
        (show e∘(C.chart i).symm=ᶠ[𝓝 (g (C.chart j x))] P by
          rw [show g (C.chart j x)=_ from xg.2];exact read)
    filter_upwards [near,move] with z zz V
    dsimp only [f,Function.comp_apply] at *
    rw [←V]
    change e ((C.chart j).symm z)=e ((C.chart i).symm ((C.chart i) ((C.chart j).symm z)))
    rw [(C.chart i).left_inv (show (C.chart j).symm z∈(C.chart i).source from zz.2)]
  have fd:DifferentiableAt ℝ f (C.chart j x):=dfg.congr_of_eventuallyEq same
  have eq:f (C.chart j x)=e x:=by simp only [f,Function.comp_apply,(C.chart j).left_inv xj]
  let J₁:=actualSpatialTransferMatrix (fderiv ℝ P (C.chart i x))
  let J₂:=actualSpatialTransferMatrix (fderiv ℝ g (C.chart j x))
  have chain:Q=J₁*J₂:=by
    dsimp only [Q,J₁,J₂]
    rw [same.fderiv_eq, ((show DifferentiableAt ℝ P (g (C.chart j x)) by
      rw [show g (C.chart j x)=_ from xg.2];exact dp).hasFDerivAt.comp _ dg.hasFDerivAt).fderiv,
      show g (C.chart j x)=_ from xg.2,c30rTod5_actual_cartesian_transfer_matrices_compose_on_the_same_spatial_frames]
  have cv:W.actualTensor a j (C.chart j x)=
      (actualFillingStationaryBlock J₂).transpose*W.actualTensor a i (C.chart i x)*actualFillingStationaryBlock J₂:=
    W.glued_covariance aS j i x ⟨xj,xi⟩
  have whole:W.actualTensor a j (C.chart j x)=
      (actualFillingStationaryBlock Q).transpose*G*actualFillingStationaryBlock Q:=by
    rw [cv,M,chain,←actualFilling_stationary_block_product,Matrix.transpose_mul]
    change _=(actualFillingStationaryBlock J₂).transpose*(actualFillingStationaryBlock J₁).transpose*G*_
    noncomm_ring
  have jd:(actualFillingStationaryBlock Q).det=Q.det:=actualFilling_stationary_block_determinant Q
  have u:IsUnit Q.det:=by
    apply isUnit_iff_ne_zero.mpr
    intro bad
    have R:=(W.physical_sign_and_frame aS (i:=j) ((C.chart j).map_source xj)).1
    rw [whole,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,jd,bad,zero_mul,mul_zero] at R
    exact lt_irrefl 0 R
  exact ⟨fd,eq,u,whole⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_actual_cartesian_transfer_matrices_compose_on_the_same_spatial_frames
#print axioms EMClassification.Tod4.c30rTod5_a_literal_native_cartesian_metric_reading_in_one_actual_room_pays_all_actual_solver_homes_at_the_same_event
