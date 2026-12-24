import C30RTod5TheSameMeasuredPositiveRegularOldFiniteHalfAndItsCanonicalOddReflectionPayTheNativeOldLapseAtItsOwnAngularMarkR3
import C30RTod6OneActualBufferedReflectedFamilyOfPositiveGravityLimitGraphsHasOneHolderExponentAndPriceForEveryTrueFirstJetAcrossTheEntireSameRegularRimBall

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric MeasureTheory
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "A" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- The signed finite compactness entry contributes its *same*
half graph and its native active jet. The measured lapse is read
on the original chosen old graph's positive event; all reflection
hypotheses, including zero trace and true lower source, are already
the fields of that one measured half. -/
theorem c30rTod5_the_same_measured_physical_finite_half_needs_only_its_actual_old_positive_events_to_pay_the_local_native_Jacobi_lapse
    (N:RestActualOriginalPhysicalEndReceipt H τ)(one:N.a=1)
    {u:Q→ℝ}{k:OpenPartialHomeomorph Q V}
    (K:RestMassActualOneGraphNativeADMBook H τ N u k)(tag:K.hasNativeWindows)
    (e:OpenPartialHomeomorph Q (ℝ×C))(a:OpenPartialHomeomorph C A)
    (ζ:ℝ×C→C)(t:ℝ×C→ℝ)(κ B:ℝ)(y:C)(ya:y∈a.source)
    (X:E→M)(q:V→Q)(G:ℝ→Cov2)(T:E→E)(W:Set E)(Wo:IsOpen W)
    (d m A₀:ℝ)(dp:0<d)(mp:0<m)(L:NNReal)
    (half:EMClassification.C30RSeatEnds.C30RTod6ActualFiniteComparisonHalfGraph
      G (Icc (0:ℝ) 1×ˢ W) (c30rTod5ActualFiniteAngularFoot (a y)) d m A₀ L)
    (b:V→ℝ):
    letI:ChartedSpace V Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    let S:=restMassActualOriginalGraphSection H τ N u
    let z:=c30rTod5ActualFiniteAngularFoot (a y)
    let J:=actualGraphTiltedRepackImmersion b
    let F:=fun p:ℝ×C=>(Real.exp (-p.1)*Real.cosh (t p))•endUnitAxis 0+c30rTod5ActualFiniteAngularFoot (a (ζ p))
    (∀i j,ContDiffOn ℝ ∞ (fun z=>G half.s z i j) W)→
    (∀z∈W,(G half.s z).det<0)→(∀z∈W,(G half.s z).transpose=G half.s z)→
    (∀z∈W,∃L:E≃L[ℝ]E,∀a b,actualFillingPair4 (G half.s z) a b=graphMinkowskiPair (L a) (L b))→
    ContDiffOn ℝ ∞ T W→(∀z∈W,T z 0=κ*z 1 ∧ T z 1=κ*z 0)→
    EqOn half.b b (ball z d∩actualGraphFaceHalf)→
    ContMDiff CutModel RModel ∞ u→ContMDiff CutModel STModel ∞ S→
    (∀x∈ball z d,0<x 0→
      ContMDiffAt NativeSpaceTimeModel STModel ∞ X (J x) ∧ X (J x)=S (q x) ∧
      G half.s (J x)=restMassActualNativeSpacetimeTensorPull X H.g (J x)∧
      mfderiv NativeSpaceTimeModel STModel X (J x) (T (J x))=H.T (X (J x)))→
    (∀p∈e.target,ζ p∈a.source→|t p|≤B)→
    (∀p∈e.target,ζ p∈a.source→F p∈ball z d→q (F p)=e.symm p)→
    ∀ε>0,∃O:Set C,IsOpen O ∧ y∈O ∧ ∃ρ>0,∀p∈e.target,
      ζ p∈O→Real.exp (-p.1)<ρ→|K.N (e.symm p)|<ε:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro S z J F smooth det sym lor Ts boost eq us ss event slope read
  have z0:z 0=0:=by simp [z,c30rTod5ActualFiniteAngularFoot,endUnitAxis]
  have trace:=half.plane z (mem_ball_self (div_pos dp (by norm_num))) z0
  refine c30rTod5_the_same_actual_regular_finite_old_half_uses_its_own_signed_maximal_extension_to_pay_the_native_old_lapse_near_each_original_corotating_foot
    N one K tag e a ζ t κ B y ya X q (G half.s) T W Wo smooth det sym lor half.refl Ts boost
    half.b half.trace d m A₀ dp mp L trace.1.2 trace.2 half.posSmooth half.lips (fun x hx=>(half.event x hx).2)
    half.price half.half us ss ?_ slope read
  intro x hx xp
  have c:half.b x=b x:=eq ⟨hx,xp⟩
  have Jc:actualGraphTiltedRepackImmersion half.b x=J x:=by
    change actualAxisRepack.symm (half.b x,x)=actualAxisRepack.symm (b x,x)
    rw [c]
  rw [Jc]
  exact event x hx xp

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_measured_physical_finite_half_needs_only_its_actual_old_positive_events_to_pay_the_local_native_Jacobi_lapse
