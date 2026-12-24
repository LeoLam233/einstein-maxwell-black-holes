import C30RSeatEndsEveryStrictlyRetainedPhysicalPointOfTheActualCoreOrEndProvidesItsOwnOpenUnchangedOrbitNeighbourhoodAndBothInstalledFourTensorGermsR3
import C30RSeatEndsTheInstalledPhysicalADMLapseGramAndShiftSwitchKeepsTheWholeUniformLinearFirstJetErrorOfTheSameMetricOnItsActualRatioAnnulusR2
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open C30RTod5ActualSameTruncationShellRoster
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {M U : Type*} [TopologicalSpace M] [TopologicalSpace U]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}
variable {T E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
variable {D : RestActualOriginalPhysicalEndReceipt H τ} {Q₀ : ActualNormalizedErnstPotentials H}
variable {K : Set (C30RBase H)} {d : C30RBase H→ℝ}
variable {A : ActualFillingOriginalInteriorAndTerminalCharts (fun q : K=>d q.val) (C30RBase H) T E}
  {L : (ℝ×E)≃L[ℝ]SpaceModel} {R : C30RTod5ActualSameTruncationShellRoster A L I} {S : Set ℝ}


open C30RSeatEnds


open scoped Matrix.Norms.Elementwise
/-- The material normalization is independent of the signed time slope.
For a positive-gravity sheet it is the physical radius, for an extreme
sheet it is one. The equality of metrics here is on the actual full
neighbourhood of the retained point, not a pointwise cap comparison. -/
theorem C30RTod5PhysicalEndModelsForTheSameRadialRoster.the_real_retained_point_of_the_installed_sheet_has_the_same_normalized_physical_tensor_and_its_entire_first_jet_in_either_material_scale
 (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q₀ A L R S)
 (l:I)(x:K)(side:x∈R.side l)(after:R.hi l<d x.val)
 (old:Bool×C30RBase H)(terminal:T)(b:Bool)(p:C30RBase H)(X:SpaceTimeModel→M)
 (t:SpaceTimeModel→ℝ)(q:SpaceTimeModel→C30RBase H)(z:SpaceTimeModel)
 (reg:PhysicalRegularAt X z)(event:X=ᶠ[𝓝 z]fun w=>(D.product (t w,q w)).val)
 (actual:q z=x.val)(m:ℝ)(written:ℝ→SpaceTimeModel→Matrix Ix4 Ix4 ℝ)
 (calibrated:∀s∈S,(fun w=>m⁻¹^2 • restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q₀ s) w)
    =ᶠ[𝓝 z]written s):
 let _:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 let e:=extChartAt CutModel p
 let i:C30RTod5SignedFillIndex H T:=.inl (b,p)
 let F:=fun w:SpaceTimeModel=>actualAxisRepack.symm (t w,e (q w))
 let G:=fun s (w:SpaceTimeModel)=>m⁻¹^2 • ((actualChartJacobian F w).transpose*
   (W.actualWholePhysicalFill old terminal).actualTensor s i (e (q w))*actualChartJacobian F w)
 x.val∈e.source→ContDiffAt ℝ ∞ F z ∧ IsUnit (actualChartJacobian F z).det ∧
 ∀s∈S,G s=ᶠ[𝓝 z]written s ∧ actualPhysicalFullMetricJet (G s) z=actualPhysicalFullMetricJet (written s) z:=by
 intro inst e i F G xp
 letI:ChartedSpace SpaceModel (C30RBase H):=inst
 obtain ⟨sm,jac,h⟩:=W.actualEndBeyondItsOwnUpperCutHasARealUnalteredInstalledMaterialTensorInEveryNativeReceivingChart l x side after old terminal b p X t q z reg event actual xp
 refine ⟨sm,jac,?_⟩
 intro s hs
 have same:G s=ᶠ[𝓝 z]written s:=by
   filter_upwards [h s hs,calibrated s hs] with w physical normalize
   exact (congrArg (fun g:Matrix Ix4 Ix4 ℝ=>m⁻¹^2 • g) physical).trans normalize
 have diff:fderiv ℝ (G s) z=fderiv ℝ (written s) z:=same.fderiv_eq
 exact ⟨same,Prod.ext same.self_of_nhds (funext (fun n=>congrArg (fun v:SpaceTimeModel→L[ℝ]Matrix Ix4 Ix4 ℝ=>v (eAxis n)) diff))⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.the_real_retained_point_of_the_installed_sheet_has_the_same_normalized_physical_tensor_and_its_entire_first_jet_in_either_material_scale
