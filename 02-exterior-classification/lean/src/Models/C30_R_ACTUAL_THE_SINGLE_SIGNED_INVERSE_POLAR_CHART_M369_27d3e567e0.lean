import TOD2_C30R_ACTUAL_THE_ORIGINAL_RAW_INVERSE_KERR_POLAR_CHART_IS_THE_TRUE_STATIONARY_FLOW_OF_THE_SAME_DIMENSIONFUL_DEVELOPED_SECTION_AS_AN_OPEN_GERM_AT_EVERY_NONPOLAR_POINT_M367
import TOD2_C30R_ACTUAL_THE_ENTIRE_ORIGINAL_ROTATION_AND_MAGNETIC_ERNST_CONSTANT_IN_EACH_POSITIVE_PHYSICAL_SECTION_ROOM_ARE_FORCED_BY_THE_UNFOLDED_MAXWELL_AND_KOMAR_ROWS_OF_ITS_ONE_DIRAC_MARK_M274
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_RADIAL_AND_AXIAL_COORDINATES_ARE_THE_PARTS_OF_THE_SAME_REGISTERED_SECOND_POTENTIAL_AND_DETERMINE_U_EVEN_AT_ZERO_CHARGE_M39

/-! Fix the actual complex Ernst value on the physical four-dimensional polar back chart, rather than selecting its imaginary sign after comparing the model to a nonzero electromagnetic sample. Both real and imaginary components of the original Coulomb potential follow with their original flux normalization. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Metric Tod4 ChartCovariance SpatialChartCovariance SpinEnd SpinClifford RestHarmonic PairedGeometry KNConverse Inverse StationaryTransform StationaryRotation
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_true_inverse_four_polar_chart_and_a_single_physical_shell_handedness_register_the_actual_original_Ernst_denominator_and_both_unphased_electromagnetic_potential_slots_everywhere_on_the_true_nonpolar_exterior
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (P:KNConverse.Parameters) (d a:ℝ) (mp:0<D.sameADMMass) (dn:0≤d) (pm:P.M=D.sameADMMass)
    (c:SpaceModel) (R:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (o:OrbitSpace H.flow H.outside)
    (Q:OrbitSpace H.flow H.outside≃ₜactualRecoveryRadialExterior (0:SpaceModel) (actualRoundInnerRadius d))
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (full:e.source=univ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (N:OrbitSpace H.flow H.outside→ℝ) (Q₀:ℂ) (y:E) (rd:d<axisRead 1 y-1) (ang:axisRead 2 y∈Ioo 0 Real.pi):
    let m:=D.sameADMMass
    let k:=actualRoundLapseScale d
    let l:=m*k
    let p:=knActualPhysicalOriginalRadialPotential H D
    let b:=fun q=>(knActualDiracSecondPotentialOnTheGenuineSection H D σ q).im
    let raw:=knActualOriginalRawFlowAndRoundSection H τ D d 0 R.symm o Q σ
    let back:=raw∘knActualQToShiftedCartesian P∘knActualUnitPolarToNativeQ m
    let U:=fun w:M=>(1-knActualRawPhysicalMarkedErnst H D w)/2
    let r:=axisRead 1 y
    let θ:=axisRead 2 y
    (∀q,0<p q ∧ 0<N q ∧ (p q)^2-(N q)^2=d^2 ∧ dist (Q q).val 0=actualRoundLapseRadius d (p q) (N q)) →
    (∀q,e q=c+l • (Q q).val) →
    (∀ρ θ φ:ℝ,m*d<ρ→b (e.symm (c+ρ • R (WithLp.toLp 2 (actualRoundAngularPoint θ φ))))= -a*Real.cos θ) →
    (∀z∈H.outside,U z≠0 ∧ knActualOriginalCoulombPotentialAt H D z/U z=Q₀) →
      U (back y)=knU r a (Real.cos θ) ∧
        knActualOriginalCoulombPotentialAt H D (back y)=Q₀*knU r a (Real.cos θ) ∧
        Complex.normSq (chiAngle (U (back y)) (Real.pi/2))=Dscale r a (Real.cos θ):=by
  intro m k l p b raw back U r θ src marked signed charge
  let z:=restActualGraphProjection y
  let f:=fun w:SpaceModel=>c+l • R (knActualDimensionlessConePolarVector d w)
  let q:=e.symm (f z)
  let w:=(σ q).val
  let N₀:=knActualUnitRoundLapse d r
  let rad:=knActualUnitRoundConeRadius d r
  let ρ:=l*rad
  have kp:0<k:=actual_round_lapse_scale_positive d
  have npos:0<N₀:=(kn_actual_explicit_radius_lapse_and_parallel_electric_log_have_their_same_actual_radial_derivatives d r dn rd).1
  have radial:ρ=m*((r-1)+N₀):=by
    change (m*k)*((r-1+N₀)/k)=_
    field_simp [kp.ne']
  have gt:m*d<ρ:=by rw [radial];exact mul_lt_mul_of_pos_left (rd.trans (lt_add_of_pos_right _ npos)) mp
  have shape:f z=c+ρ • R (WithLp.toLp 2 (actualRoundAngularPoint θ (z 2))):=by
    have cv:knActualDimensionlessConePolarVector d z=rad • WithLp.toLp 2 (actualRoundAngularPoint θ (z 2)):=by apply PiLp.ext;intro i;rfl
    change c+l • R (knActualDimensionlessConePolarVector d z)=_
    rw [cv,map_smul,smul_smul]
  have bq:b q= -a*Real.cos θ:=by
    have hb:=signed ρ θ (z 2) gt
    rwa [←shape] at hb
  obtain ⟨same,addr⟩:=kn_actual_the_true_inverse_Kerr_polar_chart_is_exactly_the_genuine_Killing_action_on_the_same_ADM_scaled_spatial_development_and_the_chosen_original_section_on_a_full_germ_of_each_interior_polar_event H D P d mp dn pm c R o Q e full σ sec p N src y rd ang marked
  have acted:back y=H.flow.eval ((m/D.a)*y 0) w:=same.self_of_nhds
  have old:knActualRawPhysicalMarkedErnst H D (back y)=knActualRawPhysicalMarkedErnst H D w:=by
    rw [acted]
    exact kn_actual_the_actual_marked_ernst_is_constant_along_the_very_same_original_Killing_flow H D w (σ q).property _
  have zero:=charge w (σ q).property
  have hz:U (back y)≠0:=by simpa only [U,old] using zero.1
  have rr:=kn_actual_the_same_real_second_potential_is_read_on_every_representative_of_the_original_orbit_without_any_boundedness_or_smoothness_of_the_section_clock H D (σ q)
  rw [sec] at rr
  have model:U (back y)=knU r a (Real.cos θ):=by
    apply kn_actual_on_the_true_round_radial_chart_the_full_original_Ernst_and_its_axial_imaginary_part_follow_from_the_one_registered_second_potential (fun _ : E=>knActualRawPhysicalMarkedErnst H D (back y)) y a θ hz
    · change -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D (back y))).re=r-1
      rw [old,←rr]
      exact addr.self_of_nhds.2.2.1
    · change (knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D (back y))).im= -a*Real.cos θ
      rw [old]
      exact bq
  have inside:back y∈H.outside:=(knActualRawPolarSectionPointInDOC H D P d 0 R.symm o Q σ y).property
  refine ⟨model,((div_eq_iff hz).mp (charge _ inside).2).trans (congrArg (fun s=>Q₀*s) model),?_⟩
  rw [model,kn_sZero_actual_angle_uses_U,knU,Complex.normSq_inv]
  change (r*r+(a*Real.cos θ)*(a*Real.cos θ))⁻¹=(r^2+a^2*(Real.cos θ)^2)⁻¹
  congr 1
  ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_inverse_four_polar_chart_and_a_single_physical_shell_handedness_register_the_actual_original_Ernst_denominator_and_both_unphased_electromagnetic_potential_slots_everywhere_on_the_true_nonpolar_exterior
