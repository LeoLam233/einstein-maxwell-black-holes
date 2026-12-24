import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_SECOND_MAXWELL_CONTRACTION_SUPPLIES_ALL_ORIGINAL_HORIZONTAL_DP_AND_DB_ROWS_IN_THE_PREFERRED_FUTURE_TRIAD_BEFOR_H5802B0A33F_M97

/-! Actual first (not the second) physical Maxwell field: the manuscript eq:potgrad
real and imaginary rows both come with the sign supplied by the same tetrad. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

open EMClassification.PairedFlux SpinEnd SwitchedFlux KNConverse

theorem first_potential_on_the_actual_original_chart_has_both_paper_signed_rows_in_its_genuine_horizontal_frame
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F K:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F K)
    (safe:∀z∈Ω,0<1+g z 0 0) (y:E) (hy:y∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let w:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U t)
    let G:=registeredAngleMetric g U w t
    let V:=fun z=>Φ z/U z
    let B:=registeredAngleFirst U Φ F K w t
    let J:=knActualNativeHorizontalSpinTetrad G y
    let L:=actualRecoveryNativeSpatialFrameBlock J
    let N:=restMassTrueGraphLapse G y
    let X:=L⁻¹ *ᵥ (actualRecoveryTrueProductShift G y).ofLp
    let E₁:=actualPairElectricWritten (readRealTwo B) y J
    let B₁:=actualPairMagneticWritten G (readRealTwo B) y J 1
    (∀v:Ix3→ℝ,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G y) v) →
    ∀i:Ix3,
      let v:=WithLp.toLp 2 (J *ᵥ frameUnit i.succ)
      fderiv ℝ (fun z=>(V z).re) y v=((-N) • E₁+cross3 X B₁) i ∧
      fderiv ℝ (fun z=>(V z).im) y v=((-N) • B₁-cross3 X E₁) i:=by
  intro U t w G V B J L N X E₁ B₁ pos
  have un:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F K P y hy (safe y hy)
  obtain ⟨conn,lor,sy,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart Ω g Er Φ F K P safe y hy pos
  obtain ⟨np,plus,gram,sp,normJ,jl⟩:=kn_actual_the_preferred_triangular_spin_frame_of_the_true_horizontal_metric_is_the_whole_spatial_part_of_an_explicit_original_oriented_normal_tetrad_without_any_further_normalization_or_pointwise_choice G y conn lor sy pos
  let ν:=restMassTrueGraphNormal G y
  have oo:0<1*J.det:=by simpa only [one_mul] using plus
  have lu:=actual_recovery_a_genuine_adapted_frame_restricts_to_an_invertible_spatial_coframe J 1 oo sp
  have hdet:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G y conn lor sy pos).1
  obtain ⟨_,_,unit,low⟩:=rest_mass_true_graph_normal_really_future_and_unit G y conn lor hdet
  have q:=rest_mass_foliation_normal_covector_reads_time G (restMassTrueGraphNormal G) (restMassTrueGraphLapse G) y ν low
  change chartB G y ν ν= -N*ν 0 at q
  rw [unit] at q
  have nu:ν 0=N⁻¹:=by apply (mul_right_inj' np.ne').mp;rw [mul_inv_cancel₀ np.ne'];linarith only [q]
  have j0:J 0 0=N⁻¹:=nu
  have time:J *ᵥ horizontalFrameY N X=frameUnit 0:=kn_actual_the_original_stationary_time_axis_is_the_image_of_the_full_shift_and_lapse_in_every_point_matched_normal_tetrad_with_its_own_spatial_shift J N np ν (actualRecoveryTrueProductShift G y) j0 sp normJ (fun _=>rfl) lu
  obtain ⟨_,sk,_,sd,_⟩:=kn_actual_a_genuine_electrovac_room_gives_the_physical_spacetime_Hodge_and_all_alternating_rows_of_both_prescribed_horizontal_fields_before_commutator_rigidity_on_one_native_chart Ω g Er Φ F K P y hy un
  have skew(i j:Ix4):readRealTwo B y i j= -readRealTwo B y j i:=by simpa only [readRealTwo,Complex.neg_re] using congrArg Complex.re (sk i j)
  have star:physicalPointDual (G y) (readRealTwo B y) 1=readImagTwo B y:=actual_writtenHodge_as_physicalPoint G B y sd.1
  have orig:iTwo (realToComplexSlot stationTime) (B y)=chartPotentialOne V y:=
    (kn_actual_the_prescribed_horizontal_fields_on_the_actual_same_section_immediately_have_both_correct_complex_potential_contractions_in_all_four_original_columns_without_any_assumption_of_zero_twist_or_spin Ω g Er Φ F K P y hy un).1
  have ud:=(((actual_originalU_smooth_on Ω Er P.ernst.ernstSmooth) y hy).contDiffAt (P.ernst.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have pd:DifferentiableAt ℝ Φ y :=((P.phiSmooth y hy).contDiffAt (P.ernst.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have vd:DifferentiableAt ℝ V y:=by
    change DifferentiableAt ℝ (fun z=>Φ z/(originalU Er) z) y
    have iv:DifferentiableAt ℝ (fun z=>(originalU Er z)⁻¹) y:=ud.inv un
    apply (pd.mul iv).congr_of_eventuallyEq
    exact Eventually.of_forall (fun z=>show Φ z/originalU Er z=Φ z*(originalU Er z)⁻¹ from div_eq_mul_inv _ _)
  intro i v
  have rows:=kn_actual_the_complex_stationary_potential_contraction_in_an_actual_source_chart_gives_both_real_gradient_rows_on_all_original_tangents B V y vd orig v
  have fr:=actualHorizontalPotGrad_in_normal_frame (G y) (readRealTwo B y) J 1 N X (Or.inl rfl) lor oo gram skew i
  change frameTwoEval (readRealTwo B y) (J *ᵥ horizontalFrameY N X) (J *ᵥ frameUnit i.succ)=horizontalElectricDerivative N X E₁ B₁ i ∧ frameTwoEval (physicalPointDual (G y) (readRealTwo B y) 1) (J *ᵥ horizontalFrameY N X) (J *ᵥ frameUnit i.succ)=horizontalMagneticDerivative N X E₁ B₁ i at fr
  rw [time,star] at fr
  exact ⟨rows.1.trans fr.1,rows.2.trans fr.2⟩

#print axioms first_potential_on_the_actual_original_chart_has_both_paper_signed_rows_in_its_genuine_horizontal_frame
end
end EMClassification.Tod3.C30RSeatFlux
