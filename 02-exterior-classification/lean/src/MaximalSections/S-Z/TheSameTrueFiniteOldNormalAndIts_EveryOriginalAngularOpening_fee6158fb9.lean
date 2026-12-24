import C30RTod5TheActualWrittenOldFiniteLapseIsExactlyTheAbsoluteNativeJacobiLapseOnThatSamePhysicalSectionR2
import C30RTod5TheActualSmoothFiniteRimsInTheirOwnCorotatingAnglePayOneEntireOldJacobiLapseTraceR2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "A" => (ℝ×ℝ)
variable {M S Y:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace Y]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- The local signed regular trace and the true positive original
graph event belong to the same selected old graph. Using the actual
physical writer on its positive half transports this local trace
directly to the existing Jacobi book at every angular opening. -/
theorem c30rTod5_the_original_old_finite_graph_and_its_same_true_positive_meridian_writer_pay_the_native_jacobi_lapse_at_every_small_angular_opening
    (N:RestActualOriginalPhysicalEndReceipt H τ)(one:N.a=1)
    {u:Q→ℝ}{κ:OpenPartialHomeomorph Q V}
    (K:RestMassActualOneGraphNativeADMBook H τ N u κ)(tag:K.hasNativeWindows)
    (e:OpenPartialHomeomorph Q (ℝ×Y))(a:OpenPartialHomeomorph Y A)
    (ζ:ℝ×Y→Y)(t:ℝ×Y→ℝ)(k b:ℝ)(y:Y)(ya:y∈a.source)
    (X:E→M)(q:V→Q)(G:Cov2)(w:V→ℝ)(T:E→E)(U:Set V)(W:Set E)(Uo:IsOpen U)
    (wS:ContDiffOn ℝ ∞ w U)(TS:ContDiffOn ℝ ∞ T W)
    (Gs:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) W)
    (gd:∀z∈W,IsUnit (G z).det)(sym:∀z∈W,(G z).transpose=G z):
    letI : ChartedSpace V Q := H.actualOrbitChartedSpace
    let σ:=restMassActualOriginalGraphSection H τ N u
    let j:=actualGraphTiltedRepackImmersion w
    let p:=actualGraphVerticalPhysicalSlope w
    let z:=c30rTod5ActualFiniteAngularFoot (a y)
    let F:=fun d:ℝ×Y=> (Real.exp (-d.1)*Real.cosh (t d)) • endUnitAxis 0 +
      c30rTod5ActualFiniteAngularFoot (a (ζ d))
    ContMDiff CutModel RModel ∞ u→
    ContMDiff CutModel STModel ∞ σ→
    z∈U→MapsTo j U W→(∀x∈U,0<stationaryGraphPressure G p (j x))→
    (∀x∈U,x 0=0→w x=0)→(∀x∈U,T (j x) 0=k*x 0 ∧ T (j x) 1=k*w x)→
    (∀d∈e.target, ζ d∈a.source→|t d|≤b)→
    (∀x∈U,0<x 0→
      MDifferentiableAt CutModel CutModel q x ∧ MDifferentiableAt NativeSpaceTimeModel STModel X (j x) ∧
      X (j x)=σ (q x) ∧
      G (j x)=restMassActualNativeSpacetimeTensorPull X H.g (j x) ∧
      mfderiv NativeSpaceTimeModel STModel X (j x) (T (j x))=H.T (X (j x)))→
    (∀d∈e.target,ζ d∈a.source→F d∈U→q (F d)=e.symm d)→
    ∀ε>0,∃O:Set Y,IsOpen O ∧ y∈O ∧ ∃δ>0,
      ∀d∈e.target,ζ d∈O→Real.exp (-d.1)<δ→ |K.N (e.symm d)|<ε:=by
  letI : ChartedSpace V Q := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  intro σ j p z F us σs zu jw pr zero slots tb exactGraph matchq
  apply c30rTod5_the_genuine_smooth_finite_old_graph_and_its_exact_positive_lapse_read_pay_the_uniform_small_lapse_in_its_own_angular_neighborhood
    e a ζ K.N t k b y ya G w T U W Uo wS TS Gs gd sym zu jw pr zero slots tb
  intro d dt angle fu
  let x:=F d
  have x0:x 0=Real.exp (-d.1)*Real.cosh (t d):=by
    simp [x,F,c30rTod5ActualFiniteAngularFoot,endUnitAxis]
  have xp:0<x 0:=by rw [x0];exact mul_pos (Real.exp_pos _) (Real.cosh_pos _)
  obtain ⟨qs,xs,_,raw,tr⟩:=exactGraph x fu xp
  have germ:X∘j=ᶠ[𝓝 x] σ∘q:=by
    have near:∀ᶠ v:V in 𝓝 x,0<v 0:=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 0)).eventually_mem xp
    exact (near.and (Uo.eventually_mem fu)).mono (fun y hp=>(exactGraph y hp.2 hp.1).2.2.1)
  have ws:DifferentiableAt ℝ w x:=(wS.contDiffAt (Uo.mem_nhds fu)).differentiableAt (by simp)
  have read:=c30rTod5_the_written_lapse_of_the_true_finite_old_graph_is_the_absolute_native_jacobi_lapse_of_that_same_old_section
    N one K tag X q w G T x us qs (σs.mdifferentiableAt (by simp)) ws xs germ raw (sym _ (jw fu)) (gd _ (jw fu)) (pr x fu) tr
  rwa [matchq d dt angle fu] at read

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_old_finite_graph_and_its_same_true_positive_meridian_writer_pay_the_native_jacobi_lapse_at_every_small_angular_opening
