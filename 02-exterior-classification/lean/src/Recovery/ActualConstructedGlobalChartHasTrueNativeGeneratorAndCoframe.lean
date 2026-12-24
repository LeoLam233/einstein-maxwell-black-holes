import integration_tod3.RecoveryActualTrueGlobalMPChartFromOrbitAndStaticClock
import integration_tod3.RecoveryActualOriginalADMChartProducesPublishedStationaryNormalization

/-! The reconstructed product chart takes the very original T to the
correct time column, and its differentiated clock and space coframe
are the actual Frechet covectors of its own coordinate functions. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function StationaryRicci ChartCovariance Tod4 RestHarmonic MPCenters ConverseGlue
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_smooth_constructed_stationary_chart_sends_true_generator
    (H : ClassificationInput (M:=M) (S:=S)) {V:Set SpaceTimeModel} (C:ChartDiffeo H.outside V)
    (α:ℝ) (a0:0<α) (line:∀x∈H.outside,∀t:ℝ,C.toFun (H.flow.eval t x)=C.toFun x+(t/α) • eAxis 0)
    (x:M) (hx:x∈H.outside) :
    mfderiv STModel STModel C.toFun x (α • H.T x)=eAxis 0 := by
  let c := fun t:ℝ=>H.flow.eval t x
  let f := C.toFun ∘ c
  let v := α⁻¹ • eAxis 0
  have e0 : c 0=x := H.flow.zero x
  have cs := ((C.smooth x hx).contMDiffAt (H.actualOutside_isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have dc : MDifferentiableAt RModel STModel c 0 := (H.complete_generator x).1.contMDiffAt.mdifferentiableAt (by simp)
  have fc : DifferentiableAt ℝ f 0 := ((show MDifferentiableAt STModel STModel C.toFun (c 0) from e0.symm ▸ cs).comp 0 dc).differentiableAt
  have d : fderiv ℝ f 0 1=mfderiv STModel STModel C.toFun x (H.T x) := by
    change fderiv ℝ (C.toFun ∘ c) 0 1=_
    rw [←mfderiv_eq_fderiv,mfderiv_comp 0 (show MDifferentiableAt STModel STModel C.toFun (c 0) from e0.symm ▸ cs)
      dc]
    change mfderiv STModel STModel C.toFun (c 0) (velocity c 0)=_
    rw [(H.complete_generator x).2 0,e0,H.flow.zero]
  have g : f=fun t:ℝ=>C.toFun x+t • v := by
    funext t
    rw [show f t=C.toFun x+(t/α) • eAxis 0 from line x hx t,div_eq_mul_inv]
    exact congrArg (fun w=>C.toFun x+w) (smul_smul t α⁻¹ (eAxis 0)).symm
  have rv : HasDerivAt (fun t:ℝ=>C.toFun x+t • v) v 0 := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add (C.toFun x))
  have rr : fderiv ℝ f 0 1=v := fc.hasFDerivAt.hasDerivAt.unique (g.symm ▸ rv)
  rw [map_smul,←d,rr]
  change α • (α⁻¹ • eAxis 0)=eAxis 0
  rw [smul_smul,mul_inv_cancel₀ a0.ne',one_smul]

theorem actual_recovery_genuine_chart_native_clock_and_space_differentials
    (H : ClassificationInput (M:=M) (S:=S)) {V:Set SpaceTimeModel} (C:ChartDiffeo H.outside V)
    (x:M) (hx:x∈H.outside) :
    let J := mfderiv STModel STModel C.toFun x
    (∀ v:TVec x,mfderiv STModel RModel (fun w=>C.toFun w 0) x v=axisRead 0 (J v)) ∧
    ∀ v:TVec x,mfderiv STModel NativeSpaceModel (actualSingleCoulombSpatialProjection ∘ C.toFun) x v=
      actualSingleCoulombSpatialProjection (J v) := by
  let T : SpaceTimeModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix4=>ℝ) 0
  let X := actualSingleCoulombSpatialProjection
  have cs := ((C.smooth x hx).contMDiffAt (H.actualOutside_isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have tcs : MDifferentiableAt STModel RModel T (C.toFun x) := by
    have t0 : ContMDiff STModel RModel ∞ T := contMDiff_iff_contDiff.mpr T.contDiff
    exact t0.contMDiffAt.mdifferentiableAt (by simp)
  have xcs : MDifferentiableAt STModel NativeSpaceModel X (C.toFun x) := by
    have x0 : ContMDiff STModel NativeSpaceModel ∞ X := contMDiff_iff_contDiff.mpr X.contDiff
    exact x0.contMDiffAt.mdifferentiableAt (by simp)
  constructor
  · intro v
    change mfderiv STModel RModel (T ∘ C.toFun) x v=_
    rw [mfderiv_comp x tcs cs,mfderiv_eq_fderiv,T.fderiv]
    rfl
  · intro v
    change mfderiv STModel NativeSpaceModel (X ∘ C.toFun) x v=_
    rw [mfderiv_comp x xcs cs,mfderiv_eq_fderiv,X.fderiv]
    rfl

#print axioms actual_recovery_smooth_constructed_stationary_chart_sends_true_generator
#print axioms actual_recovery_genuine_chart_native_clock_and_space_differentials
end
end EMClassification.Tod3.Recovery