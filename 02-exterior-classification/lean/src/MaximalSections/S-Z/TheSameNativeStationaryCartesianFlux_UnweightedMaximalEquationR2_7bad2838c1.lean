import C30RTod5TheActualUncutOldSectionSolvesItsOwnHarmonicCartesianStationaryFluxOnTheWholeMeasuredOuterTailR2
import TOD4_GRAPH_ACTUAL_OUTER_ZERO_SECTION_REAL_SHIFT_FORCE_R3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E"=>SpaceTimeModel
local notation "V"=>SpaceModel
local notation "Mat"=>Matrix Ix4 Ix4 ℝ

theorem c30rTod5_the_cartesian_flux_is_the_literally_same_frozen_stationary_full_jet
    (B:V→Mat)(i:Ix3)(a:V×V):
    c30rTod5OldHarmonicCartesianFlux B i a=
      actualGraphOuterSameStationaryFlux (fun z:E=>B (actualAxisRepack z).2) i a:=by
  unfold c30rTod5OldHarmonicCartesianFlux actualGraphOuterSameStationaryFlux
    actualGraphVerticalFrozenJetFlux actualGraphVerticalPhysicalFlux stationaryGraphSpatialFlux
    stationaryGraphNormalCoord stationaryGraphPressure chartVolumeDensity
  simp only [actualAxisRepack.apply_symm_apply] <;> rfl

/-- In the true centered Cartesian dilation, the old slope itself
does not pick up a length factor. The divergence picks up the
one positive factor from the derivative of the composition; it
is still the old equation on its actual open annulus. -/
theorem c30rTod5_the_same_cartesian_old_stationary_flux_and_the_genuine_affine_annular_height_keep_their_actual_differential_and_equation
    (B:V→Mat)(v:V→ℝ)(q:V)(ε:ℝ)(ep:0<ε)
    (O W:Set V)(Oo:IsOpen O)(Wo:IsOpen W)
    (inside:MapsTo (actualGraphOuterDilation q ε) W O)
    (vs:ContDiffOn ℝ ∞ v O):
    let a:=actualGraphOuterDilation q ε
    let h:=fun x:V=>ε⁻¹ * v (a x)
    let F:=c30rTod5OldHarmonicCartesianFlux B
    let G:=c30rTod5OldHarmonicCartesianFlux (B∘a)
    (∀y∈O,∀i,DifferentiableAt ℝ (fun x=>F i (x,actualGraphSpatialLiftSlope v x)) y) →
    (∀y∈O,(∑i:Ix3,graphDir (endUnitAxis i) (fun x=>F i (x,actualGraphSpatialLiftSlope v x)) y)=0) →
    ContDiffOn ℝ ∞ h W ∧
    ∀x∈W,fderiv ℝ h x=fderiv ℝ v (a x) ∧
      (∑i:Ix3,graphDir (endUnitAxis i) (fun y=>G i (y,actualGraphSpatialLiftSlope h y)) x)=0:=by
  intro a h F G fD equation
  have aS:ContDiff ℝ ∞ a:=contDiff_const.add (contDiff_id.const_smul ε)
  have hS:ContDiffOn ℝ ∞ h W:=contDiffOn_const.mul (vs.comp aS.contDiffOn inside)
  have hv(x:V)(X:x∈W):fderiv ℝ h x=fderiv ℝ v (a x):=by
    have g:HasFDerivAt v (fderiv ℝ v (a x)) (a x):=
      ((vs.contDiffAt (Oo.mem_nhds (inside X))).differentiableAt (by simp)).hasFDerivAt
    have d:HasFDerivAt h (ε⁻¹ • (fderiv ℝ v (a x)).comp (ε • ContinuousLinearMap.id ℝ V)) x:=
      (g.comp x (actualGraph_outer_affine_dilation_fderiv q ε x)).const_mul ε⁻¹
    rw [d.fderiv]
    apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]
    field_simp [ep.ne'] <;> ring
  refine ⟨hS,fun x X=>⟨hv x X,?_⟩⟩
  have eq(i:Ix3):(fun y=>G i (y,actualGraphSpatialLiftSlope h y))=ᶠ[𝓝 x]
      ((fun y=>F i (y,actualGraphSpatialLiftSlope v y))∘a):=by
    filter_upwards [Wo.eventually_mem X] with y Y
    have same:actualGraphSpatialLiftSlope h y=actualGraphSpatialLiftSlope v (a y):=by
      unfold actualGraphSpatialLiftSlope
      rw [hv y Y]
    unfold G F c30rTod5OldHarmonicCartesianFlux
    simp only [same,Function.comp_apply]
  have d(i:Ix3):
      graphDir (endUnitAxis i) (fun y=>G i (y,actualGraphSpatialLiftSlope h y)) x=
      ε*graphDir (endUnitAxis i) (fun y=>F i (y,actualGraphSpatialLiftSlope v y)) (a x):=by
    unfold graphDir
    rw [(eq i).fderiv_eq,
      fderiv_comp x (fD _ (inside X) i) (aS.contDiffAt.differentiableAt (by simp)),
      (actualGraph_outer_affine_dilation_fderiv q ε x).fderiv]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul] <;> rfl
  simp_rw [d]
  rw [←Finset.mul_sum,equation _ (inside X),mul_zero]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_cartesian_flux_is_the_literally_same_frozen_stationary_full_jet
#print axioms EMClassification.Tod4.c30rTod5_the_same_cartesian_old_stationary_flux_and_the_genuine_affine_annular_height_keep_their_actual_differential_and_equation
