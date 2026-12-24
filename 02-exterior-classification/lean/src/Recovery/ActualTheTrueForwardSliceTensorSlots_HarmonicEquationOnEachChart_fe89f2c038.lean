import integration_tod3.RecoveryActualClosureOfTheSameRegisteredComplexSecondMaxwellFieldGivesTheWrittenHarmonicEquationForLogLapse
import integration_tod3.RecoveryActualTheTrueOriginalStaticSectionFollowsFromItsSingleNativeMeasuredDiracBookAndPositiveScalarBranch

namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic SpinClifford SpinEnd StationaryRotation StationaryRicci ChartCovariance StationaryTransform StationaryPrimitive PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4300000

theorem actual_recovery_true_forward_slice_slots_determine_the_registered_static_metric_and_its_true_electric_matrix
    (G F:Cov2) (y:SpaceTimeModel) (N:ℝ) (v:Ix3→ℝ) (j:SpaceTimeModel→L[ℝ]ℝ) (jac:∀a:Ix3,j (eAxis a.succ)=N*v a)
    (slots:actualRecoveryForwardStaticSlots N (restMassPhysicalSpatialBlock G y) (eAxis 0) (axisRead 0).toLinearMap
      j.toLinearMap restActualGraphProjection.toLinearMap (actualRecoveryRealTwoLegs (chartB G y)) (actualRecoveryRealTwoLegs (chartB F y))):
    G y=actualRecoveryStaticBlock (N^2) (restMassPhysicalSpatialBlock G y) ∧ F y=actualRecoveryStaticElectricSlots (-N) v := by
  obtain ⟨tt,mix,_,bb,el,mag⟩:=slots
  have hor (a:Ix3) : (axisRead 0).toLinearMap (eAxis a.succ)=0:=by change (eAxis a.succ) 0=0;simp [eAxis,Ne.symm (Fin.succ_ne_zero a)]
  have ax (B:Cov2) (i k:Ix4) : actualRecoveryRealTwoLegs (chartB B y) (eAxis i) (eAxis k)=B y i k:=chartB_axes B y i k
  constructor
  · ext i k
    refine Fin.cases ?_ (fun a=>?_) i
    · refine Fin.cases ?_ (fun b=>?_) k
      · exact (ax G 0 0).symm.trans tt
      · exact (ax G 0 b.succ).symm.trans (mix _ (hor b)).1
    · refine Fin.cases ?_ (fun _=>rfl) k
      exact (ax G a.succ 0).symm.trans (mix _ (hor a)).2
  · ext i k
    refine Fin.cases ?_ (fun a=>?_) i
    · refine Fin.cases ?_ (fun b=>?_) k
      · exact (ax F 0 0).symm.trans bb
      · change F y 0 b.succ=(-N)*v b
        rw [←ax F 0 b.succ,(el _ (hor b)).2]
        change -(j (eAxis b.succ))=_
        rw [jac,neg_mul]
    · refine Fin.cases ?_ (fun b=>(ax F a.succ b.succ).symm.trans (mag _ _ (hor a) (hor b))) k
      change F y a.succ 0= -((-N)*v a)
      rw [←ax F a.succ 0,(el _ (hor a)).1]
      change j (eAxis a.succ)=_
      rw [jac,neg_mul,neg_neg]

theorem actual_recovery_the_true_native_lapse_differentiates_in_exactly_the_three_spatial_axes_of_its_written_chart
    (N:SpaceTimeModel→ℝ) (u:SpaceModel→ℝ) (t:ℝ) (q:SpaceModel) (ud:DifferentiableAt ℝ u q)
    (germ:N=ᶠ[𝓝 (restTimeWrittenSlice t q)] fun y=>Real.exp (u (restActualGraphProjection y))) (a:Ix3) :
    fderiv ℝ N (restTimeWrittenSlice t q) (eAxis a.succ)=N (restTimeWrittenSlice t q)*fderiv ℝ u q (endUnitAxis a) := by
  let y:=restTimeWrittenSlice t q
  have sp:restActualGraphProjection y=q:=rest_actual_graph_projection_slice t q
  have ud':DifferentiableAt ℝ u (restActualGraphProjection y):=sp.symm ▸ ud
  have d:HasFDerivAt (fun v:SpaceTimeModel=>Real.exp (u (restActualGraphProjection v)))
      (Real.exp (u (restActualGraphProjection y)) • ((fderiv ℝ u (restActualGraphProjection y)).comp restActualGraphProjection)) y:=
    (ud'.hasFDerivAt.comp y restActualGraphProjection.hasFDerivAt).exp
  have ax:restActualGraphProjection (eAxis a.succ)=endUnitAxis a:=by
    apply PiLp.ext;intro k
    change (if k.succ=a.succ then (1:ℝ) else 0)=(if a=k then 1 else 0)
    simp only [Fin.succ_inj,eq_comm]
  change fderiv ℝ N y (eAxis a.succ)=N y*fderiv ℝ u q (endUnitAxis a)
  rw [germ.fderiv_eq,d.fderiv,germ.self_of_nhds]
  change Real.exp (u (restActualGraphProjection y))*(fderiv ℝ u (restActualGraphProjection y) (restActualGraphProjection (eAxis a.succ)))=_
  rw [ax,sp]
  change _=Real.exp (u (restActualGraphProjection (restTimeWrittenSlice t q)))*_
  rw [rest_actual_graph_projection_slice]

theorem actual_recovery_original_written_static_harmonicity_follows_from_the_same_native_slices_and_Maxwell_field
    (G:Cov2) (B:SpaceTimeModel→Two) (h:SpatialCov2) (u:SpaceModel→ℝ)
    (t:ℝ) (q:SpaceModel)
    (diff:∀i j,DifferentiableAt ℝ (fun y=>B y i j) (restTimeWrittenSlice t q))
    (closed:dTwo (dChartTwo B (restTimeWrittenSlice t q))=0)
    (germ:∀ᶠ x in 𝓝 q,
      let y:=restTimeWrittenSlice t x
      let N:=restMassTrueGraphLapse G
      DifferentiableAt ℝ u x ∧ IsWrittenSelfDual G B y ∧ 0<(h x).det ∧ restMassPhysicalSpatialBlock G y=h x ∧
      (N=ᶠ[𝓝 y] fun z=>Real.exp (u (restActualGraphProjection z))) ∧
      actualRecoveryForwardStaticSlots (N y) (restMassPhysicalSpatialBlock G y) (eAxis 0) (axisRead 0).toLinearMap
        (fderiv ℝ N y).toLinearMap restActualGraphProjection.toLinearMap (actualRecoveryRealTwoLegs (chartB G y))
          (actualRecoveryRealTwoLegs (chartB (readRealTwo B) y))) :
    actualRecoveryDensityLaplace h u q=0 := by
  apply actual_recovery_the_second_true_Maxwell_closure_forces_the_original_written_harmonic_equation_with_no_independent_divergence G B h u t q diff closed
  filter_upwards [germ] with x hx
  let y:=restTimeWrittenSlice t x
  let N:=restMassTrueGraphLapse G
  obtain ⟨ud,dual,det,hs,lapse,sl⟩:=hx
  have L:N y=Real.exp (u x):=by
    have a:N y=Real.exp (u (restActualGraphProjection y)):=lapse.self_of_nhds
    exact a.trans (congrArg (fun z=>Real.exp (u z)) (rest_actual_graph_projection_slice t x))
  obtain ⟨metric,form⟩:=actual_recovery_true_forward_slice_slots_determine_the_registered_static_metric_and_its_true_electric_matrix G (readRealTwo B) y
    (N y) (fun a=>fderiv ℝ u x (endUnitAxis a)) (fderiv ℝ N y)
    (actual_recovery_the_true_native_lapse_differentiates_in_exactly_the_three_spatial_axes_of_its_written_chart N u t x ud lapse) sl
  change restMassPhysicalSpatialBlock G y=h x at hs
  rw [L,hs] at metric
  rw [L] at form
  exact ⟨dual,det,metric,form⟩

#print axioms actual_recovery_true_forward_slice_slots_determine_the_registered_static_metric_and_its_true_electric_matrix
#print axioms actual_recovery_original_written_static_harmonicity_follows_from_the_same_native_slices_and_Maxwell_field
end
end EMClassification.Tod3.Recovery