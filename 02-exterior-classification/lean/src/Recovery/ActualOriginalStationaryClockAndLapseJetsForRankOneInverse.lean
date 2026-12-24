import integration_tod3.RecoveryActualOriginalStaticFieldsGivePublishedC30RMatchInNativeChart
import integration_tod3.RecoveryActualMPInverseFullJets
import integration_tod3.RecoveryActualWholeStaticMPCoordinatesFromSpinDevelopedPunctures

/-! On the original manifold recover the actual derivative and zero time
leg of the same positive lapse N from N⁻¹=V(Y). Both proofs remain
valid at a critical point of V. For q=(1+V)⁻¹ the differentiated
potential is D·dN at every original tangent, not merely along rays. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 RestHarmonic MPCenters ConverseGlue SpinClifford
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_original_same_static_lapse_and_clock_jet
    (H:ClassificationInput (M:=M) (S:=S)) {k:ℕ} (P:MPCenters k) (C:ChartDiffeo H.outside (MPregion P))
    (α:ℝ) (ap:0<α) (line:∀x∈H.outside,∀t,C.toFun (H.flow.eval t x)=C.toFun x+(t/α) • eAxis 0)
    (N:M→ℝ) (np:∀x∈H.outside,0<N x)
    (same:∀x∈H.outside,(N x)⁻¹=P.mpActualSameEuclideanHarmonicDeviation (actualSingleCoulombSpatialProjection (C.toFun x)))
    (x:M) (hx:x∈H.outside) :
    let T:=α • H.T x
    let Y:=actualSingleCoulombSpatialProjection ∘ C.toFun
    let V:=P.mpActualSameEuclideanHarmonicDeviation
    let dt:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel (fun w=>C.toFun w 0) x
    let dY:TVec x→L[ℝ]SpaceModel:=mfderiv STModel NativeSpaceModel Y x
    let dN:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel N x
    let dQ:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel (fun w=>(1+V (Y w))⁻¹) x
    MDifferentiableAt STModel RModel N x ∧ dt T=1 ∧ dY T=0 ∧ dN T=0 ∧
      ∀v:TVec x,dQ v=mpScale (N x)*dN v := by
  intro T Y V dt dY dN dQ
  let π:=actualSingleCoulombSpatialProjection
  let J:TVec x→L[ℝ]SpaceTimeModel:=mfderiv STModel STModel C.toFun x
  have jt:J T=eAxis 0 := actual_recovery_smooth_constructed_stationary_chart_sends_true_generator H C α ap line x hx
  obtain ⟨tc,space⟩:=actual_recovery_genuine_chart_native_clock_and_space_differentials H C x hx
  have t0:dt T=1:=by rw [show dt T=axisRead 0 (J T) from tc T,jt];rfl
  have y0:dY T=0:=by rw [show dY T=π (J T) from space T,jt];exact rest_actual_graph_projection_axis0
  let A:=(range P.mpActualEuclideanCenter)ᶜ
  have yA : Y x∈A := (actual_recovery_spacetime_native_and_punctured_Green_regions_are_identical P _).mpr (C.mapsTo hx)
  have vS:ContDiffAt ℝ ∞ V (Y x) := P.mp_actual_real_finite_pole_Euclidean_potential_is_same_harmonic.1.contDiffAt
    ((finite_range _).isClosed.isOpen_compl.mem_nhds yA)
  let Z:=fun y:SpaceModel=>(V y)⁻¹
  have sv:∀w∈H.outside,(N w)⁻¹=V (Y w):=same
  have nz : V (Y x)≠0 := by rw [←sv x hx];exact inv_ne_zero (np x hx).ne'
  have Zm:MDifferentiableAt NativeSpaceModel RModel Z (Y x):=
    (contMDiffAt_iff_contDiffAt.mpr (vS.inv nz)).mdifferentiableAt (by simp)
  have cs:=((C.smooth x hx).contMDiffAt (H.actualOutside_isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have πm : ContMDiff STModel NativeSpaceModel ∞ π:=contMDiff_iff_contDiff.mpr π.contDiff
  have Ym:MDifferentiableAt STModel NativeSpaceModel Y x:=πm.contMDiffAt.mdifferentiableAt (by simp) |>.comp x cs
  have nE:N=ᶠ[𝓝 x] (Z ∘ Y) := (H.actualOutside_isOpen.eventually_mem hx).mono fun w hw=>by
    change N w=(V (Y w))⁻¹
    rw [←sv w hw,inv_inv]
  have nJ:= (Zm.hasMFDerivAt.comp x Ym.hasMFDerivAt).congr_of_eventuallyEq nE
  have nd:MDifferentiableAt STModel RModel N x:=nJ.mdifferentiableAt
  have nt:dN T=0:=by
    change mfderiv STModel RModel N x T=0
    rw [nJ.mfderiv]
    change mfderiv NativeSpaceModel RModel Z (Y x) (dY T)=0
    rw [y0];exact (show SpaceModel →L[ℝ] ℝ from mfderiv NativeSpaceModel RModel Z (Y x)).map_zero
  have scalar:=actual_MP_Maxwell_potential_full_fderiv id (N x) (ContinuousLinearMap.id ℝ ℝ) (np x hx) (hasFDerivAt_id _)
  have mS:=scalar.hasMFDerivAt.comp x nd.hasMFDerivAt
  have qE:(fun w=>(1+V (Y w))⁻¹)=ᶠ[𝓝 x]((fun n:ℝ=>(1+(id n)⁻¹)⁻¹) ∘ N) :=
    (H.actualOutside_isOpen.eventually_mem hx).mono fun w hw=>by change (1+V (Y w))⁻¹=(1+(N w)⁻¹)⁻¹;rw [sv w hw]
  have qJ:=(mS.congr_of_eventuallyEq qE).mfderiv
  refine ⟨nd,t0,y0,nt,?_⟩
  intro v
  change mfderiv STModel RModel (fun w=>(1+V (Y w))⁻¹) x v=_
  rw [qJ]
  rfl

#print axioms actual_recovery_original_same_static_lapse_and_clock_jet
end
end EMClassification.Tod3.Recovery