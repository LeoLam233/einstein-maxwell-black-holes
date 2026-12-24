import _native_ldh_flux_15.C30RSeatFluxFrameCovariance
import _native_ldh_flux_15.C30RSeatFluxNativeTransition
import _native_ldh_flux_15.C30RSeatFluxHarmonicMatch

/-! The actual chosen metric has a canonical unscaled ADM chart expression
and a canonical orientation-positive triad transition. Neither is chosen
independently of the graph. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd SwitchedFlux PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance Recovery KNConverse EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 5000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]


def originalSelectedHarmonicJacobian {Q:Type*}[TopologicalSpace Q] (C:ActualSpatialMetricAtlas Q)
    (k:OpenPartialHomeomorph Q SpaceModel) (y:SpaceModel):SpinRealMatrix:=
  let e:=C.chart (k.symm y)
  actualSpatialTransferMatrix (fderiv ℝ (fun z=>e (k.symm z)) y)

def originalSelectedHarmonicMetric {Q:Type*}[TopologicalSpace Q] (C:ActualSpatialMetricAtlas Q)
    (k:OpenPartialHomeomorph Q SpaceModel):SpatialCov2:=fun y=>
  let q:=k.symm y
  let J:=originalSelectedHarmonicJacobian C k y
  J.transpose*C.metric q (C.chart q q)*J

def originalSelectedHarmonicTriad {Q:Type*}[TopologicalSpace Q] (C:ActualSpatialMetricAtlas Q)
    (k:OpenPartialHomeomorph Q SpaceModel) (y:SpaceModel):SpinRealMatrix:=
  let q:=k.symm y
  actualSpinCoframe (C.metric q (C.chart q q))*originalSelectedHarmonicJacobian C k y*
    actualSpinFrame (originalSelectedHarmonicMetric C k y)

theorem true_positive_spatial_gram_pulls_across_each_actual_nonsingular_chart
    (h J:SpinRealMatrix)(sym:∀i j,h i j=h j i)(pos:∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v)
    (normal:J.det≠0):
    (∀i j,(J.transpose*h*J) i j=(J.transpose*h*J) j i) ∧
      ∀v:Tangent,v≠0→0<spinPhysicalQuadratic (J.transpose*h*J) v :=by
  have ht:h.transpose=h:=by ext i j;exact sym j i
  have trans:(J.transpose*h*J).transpose=J.transpose*h*J:=by simp [Matrix.transpose_mul,ht,Matrix.mul_assoc]
  constructor
  · intro i j;exact congrFun (congrFun trans j) i
  · intro v nv
    have nz:J *ᵥ v≠0:=by
      intro bad
      have u:=congrArg (J⁻¹.mulVec) bad
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr normal),Matrix.one_mulVec,Matrix.mulVec_zero] at u
      exact nv u
    have quad (A:SpinRealMatrix)(w:Tangent):spinPhysicalQuadratic A w=dot3 w (A *ᵥ w):=by
      simp [spinPhysicalQuadratic,dot3,Matrix.mulVec,dotProduct,Fin.sum_univ_three];ring
    have p:=pos _ nz
    rw [quad] at p ⊢
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,←dot_on_transposed_legs]
    exact p

theorem the_two_actual_smooth_orbit_marks_give_their_true_cartesian_transition_derivative
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    {R:ℝ} {k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (mark:JointOriginalHarmonicMark H D R k)(C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (y:SpaceModel)(hy:y∈k.target):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let q:=k.symm y
    let e:=C.chart q
    ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
      DifferentiableAt ℝ (fun z=>e (k.symm z)) y :=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro q e ec
  have a:ContMDiffAt CutModel NativeSpaceModel ∞ e q:=(ec q (C.memSource q)).contMDiffAt (e.open_source.mem_nhds (C.memSource q))
  have c:ContMDiffAt CutModel CutModel ∞ k.symm y:=(mark.2.2.1 y hy).contMDiffAt (k.open_target.mem_nhds hy)
  exact (contMDiffAt_iff_contDiffAt.mp (a.comp y c)).differentiableAt (by simp)

#print axioms true_positive_spatial_gram_pulls_across_each_actual_nonsingular_chart
#print axioms the_two_actual_smooth_orbit_marks_give_their_true_cartesian_transition_derivative
end
end EMClassification.Tod3.C30RSeatFlux
