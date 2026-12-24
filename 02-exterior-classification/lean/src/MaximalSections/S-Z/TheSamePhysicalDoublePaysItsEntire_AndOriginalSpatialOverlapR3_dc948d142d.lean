import C30RTod5TheGenuineSignedTerminalChangeCarriesItsOwnPhysicalCappedTubeR2
import C30RTod5GenuineSameFillingOnClosedParametersR2
import C30RTod5TheTrueOpenGraphClockAndSameMetricPullbackPayTheirFullActualPressureAndCurvatureAfterOnePhysicalRechartR5

namespace EMClassification.Tod4
open Set Filter Topology Function Matrix ContinuousLinearMap
open Tod3.SpinClifford Tod3.StationaryTransform Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false

variable {B I J:Type*}[TopologicalSpace B]{d:B→ℝ}

def c30rTod5ActualTimePreservingFourRechart (F:SpaceModel→SpaceModel)(z:SpaceTimeModel):SpaceTimeModel :=
  actualAxisRepack.symm ((actualAxisRepack z).1,F (actualAxisRepack z).2)

def c30rTod5ActualTimePreservingFourRechartLinear (F:SpaceModel→L[ℝ]SpaceModel):SpaceTimeModel→L[ℝ]SpaceTimeModel :=
  actualAxisRepack.symm.toContinuousLinearMap.comp
    (((ContinuousLinearMap.fst ℝ ℝ SpaceModel).prod (F.comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel))).comp
      actualAxisRepack.toContinuousLinearMap)

theorem c30rTod5_the_complete_stationary_transition_of_two_true_double_charts_preserves_the_same_full_physical_metric
    (C:ActualPhysicalDoubleChartCover d I SpaceModel)(S:Set ℝ)
    (W:ActualSignedGenuineSharpPhysicalPieces (J:=J) C S)(a:ℝ)(aS:a∈S)
    (i j:I):
    let F:=c30rTod5ActualTimePreservingFourRechart (C.trueTransition i j)
    let G:Cov2:=fun z=>W.actualTensor a i (actualAxisRepack z).2
    let H:Cov2:=fun z=>W.actualTensor a j (actualAxisRepack z).2
    ∃U:Set SpaceTimeModel,IsOpen U ∧
      (∀z,z∈U ↔ (actualAxisRepack z).2∈C.trueTransitionDomain i j) ∧
      ContDiffOn ℝ ∞ F U ∧
      ∀z∈U,
        (∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,L.toContinuousLinearMap=fderiv ℝ F z) ∧
        (actualAxisRepack z).2∈(C.chart i).target ∧
        (actualAxisRepack (F z)).2∈(C.chart j).target ∧
        ∀v w,chartB G z v w=chartB H (F z) (fderiv ℝ F z v) (fderiv ℝ F z w):=by
  intro F G H
  let PS:SpaceTimeModel→L[ℝ]SpaceModel:=(ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
  let PT:SpaceTimeModel→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
  let U:=PS⁻¹' C.trueTransitionDomain i j
  let f:=C.trueTransition i j
  have uo:IsOpen U:=(C.true_transition_domain_open i j).preimage PS.continuous
  have pc:ContDiffOn ℝ ∞ (fun z:SpaceTimeModel=>(PT z,f (PS z))) U:=
    PT.contDiff.contDiffOn.prodMk ((C.true_transition_smooth i j).comp PS.contDiff.contDiffOn (fun _ h=>h))
  have fs:ContDiffOn ℝ ∞ F U:=actualAxisRepack.symm.contDiff.comp_contDiffOn pc
  refine ⟨U,uo,fun _=>Iff.rfl,fs,?_⟩
  intro z zU
  let v:=PS z
  let x:ActualFillingDouble d:=(C.chart i).symm v
  have h:z∈U:=zU
  have ht:v∈C.trueTransitionDomain i j:=zU
  have src:v∈(C.chart i).target ∧ x∈(C.chart j).source:=ht
  have xi:x∈(C.chart i).source:=(C.chart i).map_target src.1
  have xv:C.chart i x=v:=(C.chart i).right_inv src.1
  have fx:f v=C.chart j x:=rfl
  have yj:(actualAxisRepack (F z)).2∈(C.chart j).target:=by
    change (actualAxisRepack (actualAxisRepack.symm ((actualAxisRepack z).1,f v))).2∈_
    rw [ContinuousLinearEquiv.apply_symm_apply,fx]
    exact (C.chart j).map_source src.2
  let L₀:=fderiv ℝ f v
  let K₀:=fderiv ℝ (C.trueTransition j i) (C.chart j x)
  let L:=c30rTod5ActualTimePreservingFourRechartLinear L₀
  let K:=c30rTod5ActualTimePreservingFourRechartLinear K₀
  have lu(w:SpaceTimeModel):actualAxisRepack (L w)=(PT w,L₀ (PS w)):=
    actualAxisRepack.apply_symm_apply _
  have ku(w:SpaceTimeModel):actualAxisRepack (K w)=(PT w,K₀ (PS w)):=
    actualAxisRepack.apply_symm_apply _
  have KL:K₀.comp L₀=ContinuousLinearMap.id ℝ SpaceModel:=by
    dsimp only [K₀,L₀]
    rw [←xv,←C.true_transition_derivative_composition i j i x xi src.2 xi,
      C.true_transition_derivative_identity i x xi]
  have LK:L₀.comp K₀=ContinuousLinearMap.id ℝ SpaceModel:=by
    dsimp only [K₀,L₀]
    rw [←xv,←C.true_transition_derivative_composition j i j x src.2 xi src.2,
      C.true_transition_derivative_identity j x src.2]
  have left:LeftInverse K L:=by
    intro w
    apply actualAxisRepack.injective
    rw [ku]
    change ((actualAxisRepack (L w)).1,K₀ (actualAxisRepack (L w)).2)=_
    rw [lu]
    exact Prod.ext rfl (DFunLike.congr_fun KL (PS w))
  have right:RightInverse K L:=by
    intro w
    apply actualAxisRepack.injective
    rw [lu]
    change ((actualAxisRepack (K w)).1,L₀ (actualAxisRepack (K w)).2)=_
    rw [ku]
    exact Prod.ext rfl (DFunLike.congr_fun LK (PS w))
  let E:SpaceTimeModel≃L[ℝ]SpaceTimeModel:=
    { toLinearEquiv:={L.toLinearMap with invFun:=K,left_inv:=left,right_inv:=right}
      continuous_toFun:=L.continuous
      continuous_invFun:=K.continuous }
  have dF:HasFDerivAt F L z:=by
    have fi:HasFDerivAt f L₀ (PS z):=
      (((C.true_transition_smooth i j).contDiffAt ((C.true_transition_domain_open i j).mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
    have fd:=fi.comp z PS.hasFDerivAt
    exact actualAxisRepack.symm.hasFDerivAt.comp z (PT.hasFDerivAt.prodMk fd)
  have dL:E.toContinuousLinearMap=fderiv ℝ F z:= dF.fderiv.symm
  refine ⟨⟨E,dL⟩,src.1,yj,?_⟩
  intro u w
  let P:=actualFillingStationaryBlock (actualSpatialTransferMatrix L₀)
  have tw(q:SpaceTimeModel):L q=actualFillingHeightMatrixApply P q:=by
    apply actualAxisRepack.injective
    exact (lu q).trans (c30rTod5_true_stationary_matrix_keeps_time_and_moves_only_the_native_spatial_columns L₀ q).symm
  have Jm:fluxTransferMatrix L=P:=by
    ext m k
    rw [fluxTransferMatrix_apply,tw]
    change (P.mulVec (fun i=>eAxis k i)) m=P m k
    simp [Matrix.mulVec,dotProduct,eAxis,mul_ite]
  have mc:=W.glued_covariance aS i j x ⟨xi,src.2⟩
  change W.actualTensor a i (C.chart i x)=
    (actualFillingStationaryBlock (actualSpatialJacobian f (C.chart i x))).transpose*
      W.actualTensor a j (C.chart j x)*actualFillingStationaryBlock (actualSpatialJacobian f (C.chart i x)) at mc
  rw [xv,←fx] at mc
  have pair:G z=P.transpose*H (F z)*P:=by
    change W.actualTensor a i v=P.transpose*
      W.actualTensor a j (actualAxisRepack (actualAxisRepack.symm ((actualAxisRepack z).1,f v))).2*P
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact mc
  rw [dF.fderiv]
  rw [←sum_smul_eAxis u,←sum_smul_eAxis w]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,chartB_axes,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [pair,←Jm,fluxTransferMatrix_pair]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_complete_stationary_transition_of_two_true_double_charts_preserves_the_same_full_physical_metric
