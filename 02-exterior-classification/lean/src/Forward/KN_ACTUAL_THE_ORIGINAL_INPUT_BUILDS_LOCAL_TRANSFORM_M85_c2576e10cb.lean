import TOD2_FORWARD_KN_ACTUAL_THE_CANONICALLY_RETIMED_PHYSICAL_INPUT_OWNS_ITS_TRUE_CHARGE_POTENTIALS_AND_CORRECTED_TWIST_WITH_THEIR_FIRST_AND_SECOND_ADM_CLOCK_WEIGHTS_M84
import TOD2_FORWARD_KN_ACTUAL_EVERY_ORIENTED_REAL_SPACETIME_BOX_OF_THE_RAW_INPUT_READS_THE_ADM_NORMALIZED_ERNST_FUNCTION_UP_TO_THE_SAME_SQUARED_CLOCK_CONSTANT_M78
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 RestHarmonic StationaryRotation StationaryTransform StationaryRicci StationaryPrimitive ChartCovariance
open scoped Topology Manifold Matrix BigOperators ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4300000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_a_registration_of_the_same_original_Ernst_on_its_real_open_box_also_registers_its_full_source_equations_and_its_true_differential
    (Ω:Set E) (g:Cov2) (Er Er' Φ:E→ℂ) (F C:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F C) (eq:EqOn Er' Er Ω):
    ActualOriginalRotationChart Ω g Er' Φ F C:=by
  have dg(y:E) (hy:y∈Ω):chartPotentialOne Er' y=chartPotentialOne Er y:=by
    have germ:Er'=ᶠ[𝓝 y]Er:=(P.ernst.isOpen.eventually_mem hy).mono (fun z hz=>eq hz)
    funext i
    exact congrArg (fun L:E→L[ℝ]ℂ=>L (eAxis i)) germ.fderiv_eq
  refine { P with
    ernst:={P.ernst with
      ernstSmooth:=P.ernst.ernstSmooth.congr eq
      ernstStationary:=?_
      Hcontract:=?_}
    fErnst:=?_ }
  · intro t y hy ht
    rw [eq ht,eq hy];exact P.ernst.ernstStationary t y hy ht
  · intro y hy;rw [dg y hy];exact P.ernst.Hcontract y hy
  · intro y hy
    change stationaryNorm (g y) stationTime=1-2*((1-Er' y)/2).re+Complex.normSq (Φ y)
    rw [eq hy];exact P.fErnst y hy

theorem kn_actual_a_bare_original_input_gives_every_event_a_genuine_oriented_stationary_Maxwell_source_box_for_the_literal_ADM_marked_Ernst_and_the_literal_rescaled_generator
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ) (p:H.outside):
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let eq:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let o':=knActualOrientationOnIdenticalOriginalRegion eq D.orientation
    let v:H'.outside:=⟨p.val,eq.symm ▸ p.property⟩
    let a:=fun y=>α*D.electric y
    let b:=fun y=>α*D.magnetic y
    ∃W:ActualAffinePhysicalBox H' v,
      (∀z∈W.dom,0<o'.sign v.val (W.coordinates z)*(actualChartJacobian W.coordinates z).det) ∧
      (∀z∈W.dom,W.metric z 0 0=α^2*H.g (W.read z).val (H.T (W.read z).val) (H.T (W.read z).val)) ∧
      ActualOriginalRotationChart W.dom W.metric (fun z=>knActualRawPhysicalMarkedErnst H D (W.read z).val)
        (W.originalPhi a b) W.originalMaxwell (W.originalCorrected a b):=by
  intro α H' eq o' v a b
  let ψ:=fun z=>α^2*D.twist z
  obtain ⟨ae,ab,atw,stat⟩:=kn_actual_one_retimed_original_input_and_one_marked_DOC_orientation_supply_both_physical_Maxwell_contractions_the_genuine_twist_contraction_and_all_three_stationary_potentials H D α (inv_pos.mpr D.a0)
  obtain ⟨W₀⟩:=actual_make_affine_physical_box H' v
  obtain ⟨W,orient⟩:=actual_orient_affine_physical_box W₀ o'
  have orig:=W.produces_originalRotationChart o' orient a b ψ ae ab atw (fun z hz t=>(stat z hz t).1) (fun z hz t=>(stat z hz t).2.1) (fun z hz t=>(stat z hz t).2.2)
  have norm(z:E) (hz:z∈W.dom):W.metric z 0 0=α^2*H.g (W.read z).val (H.T (W.read z).val) (H.T (W.read z).val):=by
    rw [kn_actual_every_true_affine_stationary_box_reads_the_exact_original_stationary_norm_as_its_time_time_entry H' W z hz]
    let y: M:=(W.read z).val
    change H.g y (α • H.T y) (α • H.T y)=α^2*H.g y (H.T y) (H.T y)
    rw [(H.g y (α • H.T y)).map_smul, (H.g y).map_smul]
    change α*(α*H.g y (H.T y) (H.T y))=_
    ring
  refine ⟨W,orient,norm,kn_actual_a_registration_of_the_same_original_Ernst_on_its_real_open_box_also_registers_its_full_source_equations_and_its_true_differential _ _ _ _ _ _ _ orig ?_⟩
  intro z hz
  let y: M:=(W.read z).val
  change ((-(α^2*H.g y (H.T y) (H.T y))-(α*D.electric y)^2-(α*D.magnetic y)^2:ℝ):ℂ)+Complex.I*((α^2*D.twist y:ℝ):ℂ)=Complex.mk (-W.metric z 0 0-(α*D.electric y)^2-(α*D.magnetic y)^2) (α^2*D.twist y)
  rw [norm z hz]
  have parts (r i:ℝ):((r:ℂ)+Complex.I*(i:ℂ))=Complex.mk r i:=by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  exact parts _ _

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_bare_original_input_gives_every_event_a_genuine_oriented_stationary_Maxwell_source_box_for_the_literal_ADM_marked_Ernst_and_the_literal_rescaled_generator
