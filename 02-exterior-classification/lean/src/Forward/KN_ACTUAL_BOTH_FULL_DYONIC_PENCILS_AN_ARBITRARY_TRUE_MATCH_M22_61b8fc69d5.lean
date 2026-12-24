import TOD2_FORWARD_KN_ACTUAL_ONE_REAL_INVERSE_CHART_TRANSFERS_THE_ORIGINAL_MAXWELL_EQUATIONS_TO_ALL_NATIVE_SHELLS_M21
import integration_tod3.RecoveryActualEndFluxLocalizedAwayFromPhysicalMPPoles

/-! The two independent native fields needed by outer flux comparisons
are smooth alternating closed on the true shifted radial exterior,
including its polar axes. Their source is one and the same original
matched physical solution; no extrapolation through any horizon. -/
namespace EMClassification.KNConverse
open Set Function Filter Topology Tod4 ConverseGlue Tod3.Recovery
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
local notation "E" => SpaceTimeModel

theorem kn_actual_native_dyonic_cartesian_pencil_is_globally_alternating
    (P:Parameters) (q s:ℝ) (z:E) :
    (knActualCartesianWrittenFaraday P q s z).transpose= -(knActualCartesianWrittenFaraday P q s z) := by
  have skew (a r:ℝ) (n:Spatial) (u v:KNModelVelocity):
      knNativeDyonicPencil a r q s n v u= -knNativeDyonicPencil a r q s n u v:=by
    let B:=knNativeDyonicPencil a r q s n
    have h (w:KNModelVelocity):B w w=0:=(kn_native_real_electric_and_magnetic_pencil_is_alternating a r q s n w).2.2
    have t:=h (u+v)
    rw [show B (u+v)=B u+B v from map_add B u v] at t
    simp only [_root_.add_apply] at t
    rw [map_add (B u) u v,map_add (B v) u v] at t
    change B v u= -(B u v)
    linarith only [t,h u,h v]
  ext i j
  change knActualCartesianFaradayNativeRows P q s z (eAxis j) (eAxis i)= -knActualCartesianFaradayNativeRows P q s z (eAxis i) (eAxis j)
  unfold knActualCartesianFaradayNativeRows
  exact skew _ _ _ _ _

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_both_physical_dyonic_pencils_of_one_true_inverse_match_are_smooth_alternating_closed
    (H:ClassificationInput (M:=M) (S:=S)) (P:Parameters) (q s:ℝ) :
    let U:=knActualShiftedFourCartesianOpen P
    ∀F:ChartDiffeo H.outside (U:Set E),
    (∀z:U,∀v w:E,let J:=mfderiv STModel STModel F.invFun z.val
      H.g (F.invFun z.val) (J v) (J w)=chartB (knActualCompactWrittenMetric P) z.val v w ∧
      H.F (F.invFun z.val) (J v) (J w)=chartB (knActualCartesianWrittenFaraday P q s) z.val v w)→
    ∀B:Cov2,B=knActualCartesianWrittenFaraday P q s ∨ B=knActualCartesianWrittenFaraday P (-s) q→
      (∀i j,ContDiffOn ℝ ∞ (fun z=>B z i j) (U:Set E)) ∧ (∀z,(B z).transpose= -B z) ∧
      ∀z∈(U:Set E),∀i j k,exteriorDerivative B z i j k=0 := by
  intro U F read
  let G:=knActualCompactWrittenMetric P
  let A:=knActualCartesianWrittenFaraday P q s
  let D:=knActualCartesianWrittenFaraday P (-s) q
  have em (z:E) (hz:z∈U):EinsteinMaxwellAt G A z:=
    actual_original_Einstein_Maxwell_transfers_to_any_real_inverse_tensor_chart H U U.isOpen F G A
      (fun y Y=>kn_actual_same_Cartesian_written_metric_true_det_negative P ⟨y,Y⟩) (fun y Y=>read ⟨y,Y⟩) z hz
  have du (z:E) (hz:z∈U):hodgeTwo G A=ᶠ[𝓝 z]D:=(U.isOpen.eventually_mem hz).mono (fun y hy=>by
    have d:=kn_actual_same_Cartesian_Faraday_physical_dual_rotates_both_charges_everywhere P q s ⟨y,hy⟩
    ext i j
    simpa only [physicalPointDual_eq_coord,one_mul] using congrArg (fun B:FourMatrix=>B i j) d)
  intro B eq
  rcases eq with rfl|rfl
  · exact ⟨fun i j=>(kn_actual_cartesian_original_g_and_F_coefficients_smooth_every_axis P q s i j).2,
      kn_actual_native_dyonic_cartesian_pencil_is_globally_alternating P q s,fun z hz=>(em z hz).2.1⟩
  · refine ⟨fun i j=>(kn_actual_cartesian_original_g_and_F_coefficients_smooth_every_axis P (-s) q i j).2,
      kn_actual_native_dyonic_cartesian_pencil_is_globally_alternating P (-s) q,?_⟩
    intro z hz i j k
    exact (actual_recovery_exterior_derivative_from_same_spacetime_two_germ (du z hz).symm i j k).trans ((em z hz).2.2 i j k)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_dyonic_cartesian_pencil_is_globally_alternating
#print axioms EMClassification.KNConverse.kn_actual_both_physical_dyonic_pencils_of_one_true_inverse_match_are_smooth_alternating_closed
