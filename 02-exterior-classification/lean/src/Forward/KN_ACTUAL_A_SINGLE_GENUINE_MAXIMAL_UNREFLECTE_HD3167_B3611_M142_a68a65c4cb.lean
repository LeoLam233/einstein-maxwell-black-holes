import TOD2_FORWARD_KN_ACTUAL_ONE_REAL_ORIGINAL_ERNST_SOURCE_PAYS_THE_SAME_PAIRED_DIRAC_ELECTRIC_FIELD_ITS_CLOSED_CURVATURE_AND_THEIR_TWO_NATIVE_DIVE_H59F45D1140_M105
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_RAISED_HORIZONTAL_CURVATURE_APPLIED_TO_THE_TRUE_SHIFT_IS_THE_SPIN_FRAME_IMAGE_OF_THE_VERY_SAME_DIRAC_CROSS_PRO_H634AFF7292_M104
import TOD2_FORWARD_KN_ACTUAL_ON_ANY_GENUINE_HORIZONTAL_SECTION_WITH_ITS_ORIGINAL_CONTACT_BOUND_ALL_ORIGINAL_MAXWELL_AND_CURVATURE_AND_SHAPE_SLOTS_OF_THE_DIRAC_BULK_ARE_CONSTRUCTED_BEFORE_RIGIDITY_M101
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_SPACELIKE_HORIZONTAL_GRAPH_HAS_THE_FULL_NONSTATIC_LAPSE_GRADIENT_IN_ITS_GENUINE_PAIRED_DIRAC_BULK_SLOT_BEF_HD3C9950E42_M107
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_SECOND_MAXWELL_CONTRACTION_SUPPLIES_ALL_ORIGINAL_HORIZONTAL_DP_AND_DB_ROWS_IN_THE_PREFERRED_FUTURE_TRIAD_BEFOR_H5802B0A33F_M97
import TOD2_FORWARD_KN_ACTUAL_THE_SOURCE_SPACELIKE_HORIZONTAL_GRAPH_AND_ORIGINAL_CONTACT_GIVE_A_SINGLE_SAME_PAIR_SLOT_WITH_ALL_FOUR_PHYSICAL_MAXWELL__H72ECCE3EBE_M110
import TOD2_FORWARD_KN_ACTUAL_ON_THE_TRUE_ORIGINAL_MAXIMAL_SECTION_THE_NONLINEAR_GAUSS_SCALAR_IS_PRECISELY_THE_ONE_UNREFLECTED_PAIRED_DIRAC_BOOK_FOR__HE8ADA278E9_M133
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open EMClassification.PairedFlux
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4900000
local notation "E" => SpaceTimeModel

theorem kn_actual_at_every_native_chart_center_of_the_actual_maximal_horizontal_section_the_entire_original_pointwise_Dirac_Gauss_book_and_its_three_dimensional_Killing_derivatives_are_produced_from_the_one_raw_Ernst_room_and_original_contact_bound
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀y∈Ω,0<1+g y 0 0) (x:SpaceModel) (hx:restTimeWrittenSlice 0 x∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let D:=registeredAngleD U t
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W t
    let F₁:=readRealTwo (registeredAngleFirst U Φ F H W t)
    let Z:=registeredAngleSecond U H W t
    let F₂:=readRealTwo Z
    let C:=actualRecoveryPrescribedNativeSpatialCurvature w U H
    let σ:=restTimeWrittenSlice 0
    let y:=σ x
    let h:SpatialCov2:=fun q=>restMassPhysicalSpatialBlock G (σ q)
    let N:=restMassTrueGraphLapse G y
    let m:=(1+g y 0 0)/(2*D y)
    let E₂:=fun q=>horizontalCurvatureDensityRead (actualHorizontalChartDensity h q) (fun i j:Ix3=>readImagTwo Z (σ q) i.succ j.succ)
    let c:=fun q=>horizontalCurvatureDensityRead (actualHorizontalChartDensity h q) (C (σ q))
    let b:=fun q=>(knActualOriginalReducedSecondPotential Er (σ q)).im
    let J:=knActualNativeHorizontalSpinTetrad G y
    let L:=actualRecoveryNativeSpatialFrameBlock J
    let Ef:=actualPairElectricWritten F₂ y J
    let X₀:=actualRecoveryTrueProductShift G y
    let v:=L⁻¹ *ᵥ X₀.ofLp
    let db:=L.transpose *ᵥ actualNativeScalarAxisDifferential b x
    let Ec:=fun q=>E₂ q-(b q/2) • c q
    let Zc:=fun q=>(h q)⁻¹ *ᵥ (C (σ q) *ᵥ (actualRecoveryTrueProductShift G (σ q)).ofLp)
    let Kr:=knActualOrthonormalCorrectedHorizontalShapeInTrueFrame G C J y
    let pot:=fun z:E=> -(knActualOriginalReducedSecondPotential Er z).re
    (∀q,σ q∈Ω → ∀u:Tangent,u≠0→0<spinPhysicalQuadratic (h q) u) → N≤m →
    Matrix.trace ((h x)⁻¹*knActualNativeOriginalSliceCoordinateShape G y)=0 →
    ∃S:ActualPairSlot,
      S.E₁=actualPairElectricWritten F₁ y J ∧ S.B₁=actualPairMagneticWritten G F₁ y J 1 ∧
      S.magnetic=actualPairMagneticWritten G F₂ y J 1 ∧ S.c=actualRecoveryNativeCurvatureInTrueFrame (C y) J ∧
      S.m=m ∧ S.n=N ∧ S.p=pot y ∧ S.K₂=matrixSq Kr ∧ (∀i j,Kr i j=Kr j i) ∧ (∑i:Ix3,Kr i i)=0 ∧
      L *ᵥ EStar S Ef (b x)=Ec x ∧ L *ᵥ cross3 v S.c=Zc x ∧
      sq3 v+(b x)^2=S.W₀ ∧ db=(-S.n) • S.magnetic-cross3 v Ef ∧
      actualHorizontalIntrinsicDivergence h E₂ x=dot3 S.c db ∧ actualHorizontalIntrinsicDivergence h c x=0 ∧
      actualHorizontalIntrinsicDivergence h Ec x=actualHorizontalIntrinsicDivergence h E₂ x-(dot3 db S.c+b x*actualHorizontalIntrinsicDivergence h c x)/2 ∧
      halfScalarCurvature S Ef v (b x) (actualHorizontalIntrinsicDivergence h Zc x)=actualNativeFullScalarCurvature h x/2 ∧
      ContDiffAt ℝ ∞ (pot∘σ) x ∧ ContDiffAt ℝ ∞ ((restMassTrueGraphLapse G)∘σ) x ∧
      actualNativeFrameD h (pot∘σ) x=S.n • Ef-cross3 v S.magnetic ∧
      actualNativeFrameD h ((restMassTrueGraphLapse G)∘σ) x=
        S.p • Ef-matrixAt Kr v-b x • S.magnetic-pRaw S.a S.j S.E₁ S.B₁-(S.n/2) • cross3 v S.c:=by
  intro U t D w W G F₁ Z F₂ C σ y h N m E₂ c b J L Ef X₀ v db Ec Zc Kr pot hp contact maximal
  obtain ⟨S,se,sb,sB,sc,sm,sn,sk,slot,e₁,z₁,mix,db₁,de,dc,es,dp,dn⟩:=kn_actual_one_true_positive_horizontal_section_and_its_own_original_contact_bound_yield_one_identical_paired_Dirac_Gauss_slot_with_all_four_EM_vectors_and_both_intrinsic_potential_and_lapse_first_rows_in_the_same_spatial_frame_before_any_zero_or_spin_conclusion Ω g Er Φ F H P safe 0 x hx (hp x hx) contact
  have pval:S.p=pot y:=slot.2.2.2.1
  obtain ⟨tr,gau⟩:=kn_actual_actual_maximality_of_the_original_spacelike_horizontal_section_turns_the_source_Gauss_equation_into_exactly_the_half_scalar_curvature_of_its_own_unrefflected_native_paired_slot_before_zero_cost Ω g Er Φ F H P safe y hx hp maximal S se sb sB sc sk slot
  have proj:restActualGraphProjection y=x:=rest_actual_graph_projection_slice 0 x
  have Gauss:halfScalarCurvature S Ef v (b x) (actualHorizontalIntrinsicDivergence h Zc x)=actualNativeFullScalarCurvature h x/2:=by simpa only [proj] using gau
  have gs:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F H P safe
  have sy(k:E):(G k).transpose=G k:=actual_registered_metric_symmetry g U W P.gSymm t k
  have pos:=hp x hx
  have hd:0<(h x).det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G y (gs.2.2 y hx) (gs.2.1 y hx) (sy y) pos).1
  obtain ⟨_,nd,_,_,_⟩:=kn_actual_a_single_original_positive_spatial_minor_gives_a_true_ambient_regular_lapse_and_fully_lowered_unit_normal_germ G Ω P.ernst.isOpen gs.1 gs.2.1 gs.2.2 y hx hd
  obtain ⟨_,_,_,axes,_,frame⟩:=kn_actual_the_preferred_triangular_spin_frame_of_the_true_horizontal_metric_is_the_whole_spatial_part_of_an_explicit_original_oriented_normal_tetrad_without_any_further_normalization_or_pointwise_choice G y (gs.2.2 y hx) (gs.2.1 y hx) (sy y) pos
  have originalSym:(knActualNativeOriginalSliceCoordinateShape G y).transpose=knActualNativeOriginalSliceCoordinateShape G y:=by
    ext i j
    change N*christoffel G y 0 j.succ i.succ=N*christoffel G y 0 i.succ j.succ
    rw [actual_Christoffel_torsion_of_matrix_symm G sy y 0 j.succ i.succ]
  have hsym:(L.transpose*knActualNativeOriginalSliceCoordinateShape G y*L).transpose=L.transpose*knActualNativeOriginalSliceCoordinateShape G y*L:=by
    simp [Matrix.transpose_mul,originalSym,Matrix.mul_assoc]
  have ksym(i j:Ix3):Kr i j=Kr j i:=by
    have ij:=congrArg (fun M:SpinRealMatrix=>M j i) hsym
    change (L.transpose*knActualNativeOriginalSliceCoordinateShape G y*L) i j-(v i*cross3 v (actualRecoveryNativeCurvatureInTrueFrame (C y) J) j+v j*cross3 v (actualRecoveryNativeCurvatureInTrueFrame (C y) J) i)/(2*N)=_
    rw [show (L.transpose*knActualNativeOriginalSliceCoordinateShape G y*L) i j=(L.transpose*knActualNativeOriginalSliceCoordinateShape G y*L) j i from ij]
    change _=(L.transpose*knActualNativeOriginalSliceCoordinateShape G y*L) j i-(v j*cross3 v (actualRecoveryNativeCurvatureInTrueFrame (C y) J) i+v i*cross3 v (actualRecoveryNativeCurvatureInTrueFrame (C y) J) j)/(2*N)
    ring
  have us:ContDiffAt ℝ ∞ U y:=((actual_originalU_smooth_on Ω Er P.ernst.ernstSmooth) y hx).contDiffAt (P.ernst.isOpen.mem_nhds hx)
  have un:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F H P y hx (safe y hx)
  have iv:=actual_real_smooth_complex_inverse U y ∞ us un
  have vform:knActualOriginalReducedSecondPotential Er=fun z=> -(1-U z)*(U z)⁻¹:=by
    funext z
    change -(sinAngle (Real.pi/2))*(1-U z)/chiAngle (U z) (Real.pi/2)=_
    rw [kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul,div_eq_mul_inv]
  have vp:ContDiffAt ℝ ∞ (knActualOriginalReducedSecondPotential Er) y:=by rw [vform];exact (contDiffAt_const.sub us).neg.mul iv
  have ps:ContDiffAt ℝ ∞ pot y:=(Complex.reCLM.contDiff.contDiffAt.comp y vp).neg
  have sσ:ContDiff ℝ ∞ σ:=contDiff_const.add restSpatialToSpaceTime.contDiff
  have native(a:E→ℝ)(ad:DifferentiableAt ℝ a y):actualNativeFrameD h (a∘σ) x=
      (fun i:Ix3=>fderiv ℝ a y (WithLp.toLp 2 (J *ᵥ frameUnit i.succ))):=by
    have own:actualSpinFrame (h x)=L:=frame.symm
    change (actualSpinFrame (h x)).transpose *ᵥ actualNativeScalarAxisDifferential (a∘σ) x=_
    rw [own]
    exact (kn_actual_the_genuine_signed_covector_of_any_original_spacetime_scalar_on_one_clock_slice_acts_on_the_same_physical_current_in_spatial_and_in_full_orthonormal_coordinates 0 x J axes a ad 0).1
  exact ⟨S,se,sb,sB,sc,sm,sn,pval,sk,ksym,tr,e₁,z₁,mix,db₁,de,dc,es,Gauss,ps.comp x sσ.contDiffAt,nd.comp x sσ.contDiffAt,
    (native pot (ps.differentiableAt (by simp))).trans dp,(native _ (nd.differentiableAt (by simp))).trans dn⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_at_every_native_chart_center_of_the_actual_maximal_horizontal_section_the_entire_original_pointwise_Dirac_Gauss_book_and_its_three_dimensional_Killing_derivatives_are_produced_from_the_one_raw_Ernst_room_and_original_contact_bound
