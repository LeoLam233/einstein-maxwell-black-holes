import TOD2_FORWARD_KN_ACTUAL_A_NONZERO_NATIVE_AXIAL_READ_IN_THE_ORIGINAL_UNSCALED_ROUND_REGION_PRODUCES_A_REAL_LOW_DOC_EVENT_AND_AN_OPEN_RADIAL_BAND_WITH_ONE_FUTURE_CROSSING_DIRECTION_M78
import TOD6_OTHER_END_ACTUAL_THE_TRUE_SELECTED_AF_LINE_IN_BOTH_TIME_DIRECTIONS_EXCLUDES_AN_INTERIOR_LOW_SIDE_FOR_A_PHYSICAL_LEVEL_BAND_WITH_EITHER_TIME_ORIENTATION_R3
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric RestHarmonic Tod4
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_original_DOC_forces_its_native_round_Cartan_constant_to_vanish_before_identifying_the_Kerr_Newman_model_without_any_horizon_axis_or_angular_zero
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ) (mp:0<D.sameADMMass)
    (Y:OrbitSpace H.flow H.outside→SpaceModel) (c:SpaceModel) (d k:ℝ) (dn:0≤d)
    (E:(OrbitSpace H.flow H.outside)≃ₜactualRecoveryRadialExterior c (D.sameADMMass*d)) (read:∀q,(E q).val=Y q)
    (N:OrbitSpace H.flow H.outside→ℝ) (np:∀q,0<N q):
    let p:=knActualPhysicalOriginalRadialPotential H D
    let P:=fun z:M=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D z)).re
    let L:(z:M)→TVec z→L[ℝ]ℝ:=fun z=>mfderiv STModel RModel P z
    (∀q,0<p q) → (∀q,p q^2-N q^2=d^2) → (∀q,dist (Y q) c=D.sameADMMass*(p q+N q)) →
    (∀z∈H.outside,MDifferentiableAt STModel RModel P z) →
    ContinuousOn (fun z=>L z (H.timeDirection z)) H.outside →
    (∀v:H.actualOutsideOpen,∃w:TVec v.val,(∀l,L v.val l=H.g v.val w l) ∧
      ∃δ>0,H.g v.val w w=δ*((N (H.actualOrbitProjection v)/D.sameADMMass)^2-k^2)) →
    k=0:=by
  intro p P L pp sq rad diff cont phys
  by_contra non
  obtain ⟨b,ε,pos,⟨z,hz,zlow⟩,⟨v,hv,far⟩,sign⟩:=kn_actual_a_nonzero_true_Cartan_constant_in_the_physical_round_DOC_would_force_a_low_original_event_below_one_single_unidirectional_radial_barrier_and_below_the_entire_one_distant_Killing_line H D mp Y c d k dn non E read N np pp sq rad cont phys
  have low:b-ε<b:=sub_lt_self _ pos
  have high:b<b+ε:=lt_add_of_pos_right _ pos
  have close(x:M) (h:P x∈Ioo (b-ε) (b+ε)):abs (P x-b)<ε:=abs_lt.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have conn:=H.the_original_two_way_far_line_propagates_its_high_scalar_side_throughout_the_DOC_for_either_uniform_orientation_of_one_true_timelike_band v hv P (l:=b-ε) (s:=b) (r:=b+ε) low high diff far
    (sign.imp (fun sg x hx band w wf=>(sg x hx (close x band) w wf).le) (fun sg x hx band w wf=>(sg x hx (close x band) w wf).le))
  exact (not_lt_of_ge (conn z hz)) zlow

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_DOC_forces_its_native_round_Cartan_constant_to_vanish_before_identifying_the_Kerr_Newman_model_without_any_horizon_axis_or_angular_zero
