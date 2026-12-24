import TOD2_FORWARD_KN_ACTUAL_THE_RAW_INPUT_MAKES_ITS_OWN_ADM_ERNST_SMOOTH_EVERYWHERE_AND_ITS_TRUE_RADIAL_POTENTIAL_SMOOTH_WHEREVER_THE_ACTUAL_PHYSICAL_RADIAL_VALUE_IS_POSITIVE_M79
import TOD2_FORWARD_KN_ACTUAL_FOR_EVERY_RADIAL_THRESHOLD_THE_SAME_ORIGINAL_ADM_HARMONIC_ELECTROMAGNETIC_SCALAR_IS_STRICTLY_ABOVE_IT_ALONG_ONE_TRUE_FIXED_REMOTE_KILLING_LINE_FOR_ALL_TIME_M74
import DOC_ACTUAL_SIMPLY_CONNECTED_R2
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3750000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_true_positive_lapse_and_nonnegative_gap_propagate_the_sign_of_the_same_marked_second_Ernst_potential_from_the_actual_ADM_end_to_every_DOC_event_and_orbit
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<D.sameADMMass) (N:OrbitSpace H.flow H.outside→ℝ)
    (lapse:∀q,0<N q) (gap:∀q,0≤(knActualPhysicalOriginalRadialPotential H D q)^2-(N q)^2):
    let P:=fun x=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D x)).re
    (∀x∈H.outside,0<P x) ∧
      (∀q,0<knActualPhysicalOriginalRadialPotential H D q ∧ 0<knActualPhysicalOriginalRadialPotential H D q+N q) ∧
      ContMDiffOn STModel RModel ∞ P H.outside:=by
  intro P
  have pr(z:H.actualOutsideOpen):knActualPhysicalOriginalRadialPotential H D (H.actualOrbitProjection z)=P z.val:=
    kn_actual_the_same_real_second_potential_is_read_on_every_representative_of_the_original_orbit_without_any_boundedness_or_smoothness_of_the_section_clock H D z
  have non(q:OrbitSpace H.flow H.outside):knActualPhysicalOriginalRadialPotential H D q≠0:=by
    intro zero;have h:=gap q;rw [zero,zero_pow (by decide:2≠0),zero_sub] at h
    exact (not_lt_of_ge h) (neg_neg_of_pos (sq_pos_of_pos (lapse q)))
  have nz(x:M) (hx:x∈H.outside):P x≠0:=by
    let z:H.actualOutsideOpen:=⟨x,hx⟩
    exact (pr z) ▸ non (H.actualOrbitProjection z)
  let Eo:=knActualRawPhysicalMarkedErnst H D
  let u:=fun a:ℂ=>(1-a)/2
  have form(y:ℂ):knActualReducedErnstValueAt y= -(1-u y)/u y:=by
    change -(sinAngle (Real.pi/2))*(1-u y)/chiAngle (u y) (Real.pi/2)=_
    rw [KNConverse.kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul]
  have sm:ContMDiffOn STModel RModel ∞ P H.outside:=by
    intro x hx
    have un:u (Eo x)≠0:=by
      intro zero;apply nz x hx
      change -(knActualReducedErnstValueAt (Eo x)).re=0
      rw [form,zero,div_zero];simp
    have us:ContDiffAt ℝ ∞ u (Eo x):=by dsimp only [u];fun_prop
    have rr:ContDiffAt ℝ ∞ (fun y=> -(knActualReducedErnstValueAt y).re) (Eo x):=by
      have h:ContDiffAt ℝ ∞ (fun y=> -(1-u y)/u y) (Eo x):=by
        simp only [div_eq_mul_inv]
        exact (contDiffAt_const.sub us).neg.mul (kn_actual_smooth_inverse_of_a_complex_scalar_on_a_real_normed_space u (Eo x) ∞ us un)
      have o:ContDiffAt ℝ ∞ (fun y=>knActualReducedErnstValueAt y) (Eo x):=h.congr_of_eventuallyEq (Eventually.of_forall form)
      exact (Complex.reCLM.contDiff.contDiffAt.comp _ o).neg
    have ec:ContMDiffAt STModel 𝓘(ℝ,ℂ) ∞ Eo x:=(kn_actual_the_true_original_ADM_marked_Ernst_itself_is_smooth_on_the_entire_DOC_before_any_model_recognition_from_the_one_original_input H D).contMDiffAt (H.actualOutside_isOpen.mem_nhds hx)
    exact ((contMDiffAt_iff_contDiffAt.mpr rr).comp x ec).contMDiffWithinAt
  obtain ⟨v,hv,far,_⟩:=kn_actual_each_scalar_barrier_threshold_admits_one_genuine_remote_original_Killing_line_above_it_at_all_real_times_communicating_in_both_directions_with_every_original_DOC_event H τ D mp 0
  have po:0<P (H.selectedEnd.ι v):=by have h:=far 0;rwa [H.flow.zero] at h
  let lab:H.FarLabel:=⟨v,hv⟩
  have ip:H.selectedEnd.ι v∈H.outside:=(H.actualTailCut_val lab) ▸ (H.actualTailCut lab).val.property
  let _:SimplyConnectedSpace H.outside:=H.actualOutside_simplyConnected
  have conn:IsPreconnected H.outside:=isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have pos(x:M) (hx:x∈H.outside):0<P x:=by
    by_contra! fail
    obtain ⟨y,hy,zero⟩:=conn.intermediate_value hx ip sm.continuousOn (show (0:ℝ)∈Icc (P x) (P (H.selectedEnd.ι v)) from ⟨fail,po.le⟩)
    exact nz y hy zero
  refine ⟨pos,?_,sm⟩
  intro q
  let z:=D.product (0,q)
  have good:0<knActualPhysicalOriginalRadialPotential H D q:=by
    have r:=pr z;rw [show H.actualOrbitProjection z=q from D.orbit 0 q] at r
    exact r.symm ▸ pos z.val z.property
  exact ⟨good,add_pos good (lapse q)⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_positive_lapse_and_nonnegative_gap_propagate_the_sign_of_the_same_marked_second_Ernst_potential_from_the_actual_ADM_end_to_every_DOC_event_and_orbit
