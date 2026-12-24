import TOD2_FORWARD_KN_ACTUAL_AN_ARBITRARY_SMALL_TRUE_LAPSE_BAND_IS_ONE_CONNECTED_OPEN_ORIGINAL_SPATIAL_REGION_AND_CONTAINS_PHYSICAL_POINTS_STRICTLY_BELOW_EACH_OF_ITS_LEVELS_M75
import TOD2_FORWARD_KN_ACTUAL_THE_SMALL_ORIGINAL_RADIAL_REGION_HAS_ONE_FUTURE_SIGN_ON_THE_WHOLE_PHYSICAL_TIMELIKE_CONE_EVEN_WHEN_THE_STATIONARY_GENERATOR_IS_SPACELIKE_M77
import TOD2_FORWARD_KN_ACTUAL_FOR_EVERY_RADIAL_THRESHOLD_THE_SAME_ORIGINAL_ADM_HARMONIC_ELECTROMAGNETIC_SCALAR_IS_STRICTLY_ABOVE_IT_ALONG_ONE_TRUE_FIXED_REMOTE_KILLING_LINE_FOR_ALL_TIME_M74
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric RestHarmonic Tod4
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_a_nonzero_true_Cartan_constant_in_the_physical_round_DOC_would_force_a_low_original_event_below_one_single_unidirectional_radial_barrier_and_below_the_entire_one_distant_Killing_line
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ) (mp:0<D.sameADMMass)
    (Y:OrbitSpace H.flow H.outside→SpaceModel) (c:SpaceModel) (d k:ℝ) (dn:0≤d) (kn:k≠0)
    (E:(OrbitSpace H.flow H.outside)≃ₜactualRecoveryRadialExterior c (D.sameADMMass*d)) (read:∀q,(E q).val=Y q)
    (N:OrbitSpace H.flow H.outside→ℝ) (np:∀q,0<N q):
    let p:=knActualPhysicalOriginalRadialPotential H D
    let P:=fun z:M=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D z)).re
    let L:(z:M)→TVec z→L[ℝ]ℝ:=fun z=>mfderiv STModel RModel P z
    (∀q,0<p q) → (∀q,p q^2-N q^2=d^2) → (∀q,dist (Y q) c=D.sameADMMass*(p q+N q)) →
    ContinuousOn (fun z=>L z (H.timeDirection z)) H.outside →
    (∀v:H.actualOutsideOpen,∃w:TVec v.val,(∀l,L v.val l=H.g v.val w l) ∧
      ∃δ>0,H.g v.val w w=δ*((N (H.actualOrbitProjection v)/D.sameADMMass)^2-k^2)) →
    ∃b ε:ℝ,0<ε ∧ (∃z∈H.outside,P z<b) ∧
      (∃u:SpaceModel,H.R<‖u‖ ∧ ∀t:ℝ,b<P (H.flow.eval t (H.selectedEnd.ι u))) ∧
      ((∀x∈H.outside,abs (P x-b)<ε→∀v,FutureTimelike H.g H.timeDirection x v→0<L x v) ∨
      (∀x∈H.outside,abs (P x-b)<ε→∀v,FutureTimelike H.g H.timeDirection x v→L x v<0)):=by
  intro p P L pp sq rad cont phys
  let μ:=D.sameADMMass
  let n:=μ*abs k
  have npos:0<n:=mul_pos mp (abs_pos.mpr kn)
  let s:=Real.sqrt (d^2+n^2)
  let b:=Real.sqrt (d^2+(n/2)^2)
  have W:=kn_actual_a_true_full_round_mass_shell_has_preconnected_small_lapse_sublevels_and_original_physical_representatives_below_every_threshold Y c μ d mp dn E read p N pp np sq rad n npos
  have low:=kn_actual_a_true_full_round_mass_shell_has_preconnected_small_lapse_sublevels_and_original_physical_representatives_below_every_threshold Y c μ d mp dn E read p N pp np sq rad (n/2) (half_pos npos)
  have bo:b<s:=by
    apply Real.sqrt_lt_sqrt (by positivity)
    nlinarith only [sq_pos_of_pos npos]
  let ε:=(s-b)/2
  have ep:0<ε:=half_pos (sub_pos.mpr bo)
  let O:Set M:={z|z∈H.outside ∧ P z<s}
  have orig:=kn_actual_stationary_original_ernst_sublevel_lifts_its_preconnected_orbit_band_and_every_low_point_to_the_whole_physical_DOC_in_its_true_registered_product H D s W.2.2.1 W.2.2.2
  obtain ⟨_,inside⟩:=kn_actual_stationary_original_ernst_sublevel_lifts_its_preconnected_orbit_band_and_every_low_point_to_the_whole_physical_DOC_in_its_true_registered_product H D b low.2.2.1 low.2.2.2
  obtain ⟨u,hu,far,_⟩:=kn_actual_each_scalar_barrier_threshold_admits_one_genuine_remote_original_Killing_line_above_it_at_all_real_times_communicating_in_both_directions_with_every_original_DOC_event H τ D mp b
  have tim(x:M) (hx:x∈O):∃w:TVec x,(∀v,L x v=H.g x w v) ∧ H.g x w w<0:=by
    let Z:H.actualOutsideOpen:=⟨x,hx.1⟩
    let q:=H.actualOrbitProjection Z
    have reg:p q=P x:=kn_actual_the_same_real_second_potential_is_read_on_every_representative_of_the_original_orbit_without_any_boundedness_or_smoothness_of_the_section_clock H D Z
    have sub:p q<s:=reg.symm ▸ hx.2
    have l:N q<n:=(W.2.1 q).mp sub
    have a:N q/μ<abs k:=(div_lt_iff₀ mp).mpr (by simpa only [n,mul_comm] using l)
    have s2:(N q/μ)^2<k^2:=by simpa only [sq_abs] using (sq_lt_sq₀ (div_nonneg (np q).le mp.le) (abs_nonneg k)).mpr a
    obtain ⟨w,ev,δ,pos,eq⟩:=phys Z
    exact ⟨w,ev,eq.trans_lt (mul_neg_of_pos_of_neg pos (sub_neg.mpr s2))⟩
  have sign:=kn_actual_on_a_connected_genuine_spacetime_band_one_signed_native_timelike_gradient_suffices_to_fix_the_entire_original_future_cone_globally_without_identifying_the_stationary_time_field_with_its_orientation H O orig.1 L (cont.mono (fun _ h=>h.1)) tim
  have inc (x:M) (hx:x∈H.outside) (band:abs (P x-b)<ε):x∈O:=by
    refine ⟨hx,?_⟩
    have v:= (abs_lt.mp band).2
    change P x-b<(s-b)/2 at v
    linarith only [v,bo]
  refine ⟨b,ε,ep,inside,⟨u,hu,far⟩,?_⟩
  exact sign.imp (fun sg x hx band=>sg x (inc x hx band)) (fun sg x hx band=>sg x (inc x hx band))

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_nonzero_true_Cartan_constant_in_the_physical_round_DOC_would_force_a_low_original_event_below_one_single_unidirectional_radial_barrier_and_below_the_entire_one_distant_Killing_line
