import integration_tod3.RestActualNativeSpacetimeTensorPull
import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_REAL_TAIL_ELECTROVAC_R7
open Set Filter Function Topology
open scoped Topology ContDiff Manifold BigOperators Matrix
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- Direct registration of a genuine smooth immersed four-dimensional
source into the original physical equations. Each point uses an open
ambient chart through that actual event; the proof works on the entered
horizon itself and on BOTH signed radial sides. No global orientation
of the angular source or injectivity across different labels is needed.
The outputs are the contractions of H.g,H.F with the derivative of s
itself, not coordinate fields given by a model. -/
theorem every_actual_signed_four_dimensional_immersion_into_the_original_solution_reads_the_true_Einstein_Maxwell_equations_and_the_Lorentz_determinant_on_its_whole_open_source
    (H:ClassificationInput (M:=M) (S:=S))(s:SpaceTimeModel→M)(U:Set SpaceTimeModel)(uo:IsOpen U)
    (reg:∀x∈U,ContMDiffAt NativeSpaceTimeModel STModel ∞ s x ∧ Injective (mfderiv NativeSpaceTimeModel STModel s x)):
    let g:=restMassActualNativeSpacetimeTensorPull s H.g
    let F:=restMassActualNativeSpacetimeTensorPull s H.F
    (∀i j,ContDiffOn ℝ ∞ (fun z=>g z i j) U) ∧
      (∀i j,ContDiffOn ℝ ∞ (fun z=>F z i j) U) ∧ (∀z,(g z).transpose=g z) ∧ (∀z,(F z).transpose= -F z) ∧
      ∀z∈U,(g z).det<0 ∧ EinsteinMaxwellAt g F z:=by
  intro g F
  have sC:ContMDiffOn NativeSpaceTimeModel STModel ∞ s U:=fun x hx=>(reg x hx).1.contMDiffWithinAt
  refine ⟨rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor s H.g H.g_smooth U uo sC,
    rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor s H.F H.F_smooth U uo sC,?_,?_,?_⟩
  · intro z
    ext i j
    exact H.norm_original_g_is_symmetric_at_physical_tangents (s z) _ _
  · intro z
    ext i j
    let v:=mfderiv NativeSpaceTimeModel STModel s z (eAxis i)
    let w:=mfderiv NativeSpaceTimeModel STModel s z (eAxis j)
    have a:=H.F_alt (s z) (v+w)
    change H.F (s z) (v+w) (v+w)=0 at a
    rw [map_add] at a
    simp only [_root_.add_apply,map_add] at a
    change H.F (s z) w v= -(H.F (s z) v w)
    linarith only [a,H.F_alt (s z) v,H.F_alt (s z) w]
  · intro z hz
    let p:=s z
    let e:=extChartAt STModel p
    let f:=e∘s
    let O:=U∩s ⁻¹' e.source
    have op:IsOpen O:=sC.continuousOn.isOpen_inter_preimage uo (isOpen_extChartAt_source p)
    have zx:z∈O:=⟨hz,mem_extChartAt_source p⟩
    have ec:ContMDiffOn STModel NativeSpaceTimeModel ∞ e e.source:=by
      simpa only [e,extChartAt_source] using (contMDiffOn_extChartAt:ContMDiffOn STModel NativeSpaceTimeModel ∞ (extChartAt STModel p) (chartAt SpaceTimeModel p).source)
    have fc:ContDiffOn ℝ ∞ f O:=contMDiffOn_iff_contDiffOn.mp (ec.comp (sC.mono inter_subset_left) (fun y hy=>hy.2))
    have maps:MapsTo f O e.target:=fun y hy=>e.map_source hy.2
    have read(B:MetricField M):EqOn (restMassActualNativeSpacetimeTensorPull s B) (actualCoordinatePull f (coordTensor B p)) O:=
      fun y hy=>rest_mass_actual_native_spacetime_tensor_reads_any_written_ambient s B y p (reg y hy.1).1 hy.2
    have rank(y:SpaceTimeModel)(hy:y∈O):IsUnit (actualChartJacobian f y).det:=by
      have df:=((fc y hy).contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
      have target:=maps hy
      have dback:MDifferentiableAt NativeSpaceTimeModel STModel e.symm (f y):=
        by
        have eb : ContMDiffOn NativeSpaceTimeModel STModel ∞ e.symm e.target := contMDiffOn_extChartAt_symm p
        exact (eb.contMDiffAt ((isOpen_extChartAt_target p).mem_nhds target)).mdifferentiableAt (by decide)
      have same:s=ᶠ[𝓝 y](e.symm∘f):= (op.eventually_mem hy).mono (fun x hx=>(e.left_inv hx.2).symm)
      have deriv:=((dback.hasMFDerivAt.comp y df.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq same).mfderiv
      have inject:Injective (fderiv ℝ f y):=by
        intro v w eq
        apply (reg y hy.1).2
        rw [deriv]
        exact congrArg (mfderiv NativeSpaceTimeModel STModel e.symm (f y)) eq
      let D:=fderiv ℝ f y
      let A:SpaceTimeModel≃L[ℝ]SpaceTimeModel:=(LinearEquiv.ofBijective D.toLinearMap ⟨inject,LinearMap.injective_iff_surjective.mp inject⟩).toContinuousLinearEquiv
      have mat:actualChartJacobian f y=fluxTransferMatrix D:=by
        ext i j
        exact (actual_axis_jacobian f y df i j).trans (fluxTransferMatrix_apply D i j).symm
      rw [mat,fluxTransferMatrix_det]
      exact A.toLinearEquiv.isUnit_det'
    have neg(x:SpaceTimeModel)(hx:x∈e.target):(coordTensor H.g p x).det<0:=
      norm_actual_original_coordTensor_metric_det_negative H.g H.lorentz p x hx
    refine ⟨?_,?_⟩
    · change (restMassActualNativeSpacetimeTensorPull s H.g z).det<0
      rw [read H.g zx]
      exact actual_coordinatePull_negative_det (coordTensor H.g p) f z (neg _ (maps zx)) (rank z zx)
    · apply (norm_actual_EinsteinMaxwellAt_congr_same_open_tensor_germs O op _ _ _ _ (read H.g) (read H.F) z zx).mpr
      exact norm_actual_EinsteinMaxwell_pulls_through_any_regular_written_chart (coordTensor H.g p) (coordTensor H.F p) f O e.target op (isOpen_extChartAt_target p) fc maps rank
        (fun i j=>H.g_smooth p (eAxis i) (eAxis j)) (fun i j=>H.F_smooth p (eAxis i) (eAxis j))
        (norm_actual_original_coordTensor_metric_symmetric_of_signature H.g H.lorentz p)
        (fun y _=>norm_actual_original_coordTensor_alternates H.F H.F_alt p y) neg (fun y hy=>H.equations p y hy) z zx

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_actual_signed_four_dimensional_immersion_into_the_original_solution_reads_the_true_Einstein_Maxwell_equations_and_the_Lorentz_determinant_on_its_whole_open_source
