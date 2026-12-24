import TOD2_REALIZATION_KN_OFFSHELL_S0_TRANSFORMED_COMPLEX_COEFFICIENT_R4
import TOD2_FORWARD_KN_ACTUAL_THE_OLD_KILLING_NORM_AND_BOTH_GENUINE_ERNST_SCALARS_PAY_THE_TRUE_SHIFT_LENGTH_AND_THE_ORIGINAL_ROTATION_CONSTANT_M51
import TOD2_FORWARD_KN_ACTUAL_ON_THE_WHOLE_RAW_COMMUNICATION_DOMAIN_THE_HORIZONTAL_TRANSFORM_IS_A_GENUINE_LORENTZ_METRIC_FROM_ONE_ORIGINAL_LAPSE_AND_THE_ACTUAL_CLOCK_OF_THE_LATER_SECTION_M87
import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_HORIZONTAL_SHIFT_COVECTOR_AND_SPATIAL_METRIC_ON_A_PHYSICAL_FINITE_FACE_HAVE_AN_EXACT_CLOCK_FREE_TWO_TANGENT_HF4EBA116D9_M100
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_GOOD_ADM_CUT_AND_TWO_ZERO_FIRST_MAXWELL_COMPONENTS_OF_EACH_ACTUAL_POINT_SLOT_ALONE_FIX_THE_GLOBAL_PHASED_C_HE54B8DCDA6_M120

/-! Read the time-time coefficient of the genuine transformed spacetime, not a model.  The original two finite-sphere fluxes fix the complex constant itself, before taking its norm.  Nonvanishing of g(T,T) is never used. -/
namespace EMClassification.Tod3.Recovery
open KNConverse
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11500000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_same_two_original_ADM_fluxes_and_true_zero_Dirac_Maxwell_field_compute_the_time_time_slot_of_the_physical_transformed_spacetime_everywhere_on_the_DOC_including_the_ergosurface
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mass:0<D.sameADMMass) (s:ℝ) (sc:D.cutRadius<s) (sp:0<s)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (os:∀q,H.actualOrbitProjection (σo q)=q)
    (ssq:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ:ℝ)
    (slots:OrbitSpace H.flow H.outside→ActualPairSlot) (K:OrbitSpace H.flow H.outside→M3)
    (Ef X db:OrbitSpace H.flow H.outside→V3) (b₀:OrbitSpace H.flow H.outside→ℝ)
    (source:∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (slots q) (K q) (Ef q) (X q) (db q) (b₀ q))
    (zero:∀q,(slots q).E₁=0 ∧ (slots q).B₁=0):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let far:=D.A.toPhysicalChart
    let Qe:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation s
    let Qm:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation s
    let Q:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    ContMDiff CutModel STModel ∞ σ → ∀x∈H.outside,
      let Er:=knActualRawPhysicalMarkedErnst H D x
      let U:ℂ:=(1-Er)/2
      let V:=knActualReducedErnstValueAt Er
      let T:=D.a⁻¹ • H.T x
      knActualOriginalCoulombPotentialAt H D x/U=Q ∧
        met x T T=1-(-V.re)^2-V.im^2-(Real.sqrt (Complex.normSq Q))^2:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro met far Qe Qm Q ss x hx Er U V T
  let Φ:=knActualOriginalCoulombPotentialAt H D x
  let phase:=Complex.mk (Real.cos θ) (Real.sin θ)
  let δ:=Complex.normSq U
  let dt:E→L[ℝ]ℝ:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
  have zphase:phase≠0:=by
    have unit:Complex.normSq phase=1:=by
      change Real.cos θ*Real.cos θ+Real.sin θ*Real.sin θ=1
      nlinarith only [Real.sin_sq_add_cos_sq θ]
    intro h
    rw [h,Complex.normSq_zero] at unit
    exact zero_ne_one unit
  have pr:phase*Φ/U=phase*Q:=
    (kn_actual_the_two_zero_first_Maxwell_slots_of_the_same_global_unreflected_Dirac_geometry_force_the_entire_phased_physical_charge_to_Ernst_ratio_to_be_its_two_measured_Faraday_fluxes_over_positive_ADM_mass_at_every_original_DOC_event H τ D mass s sc sp θ σ ssq C slots K Ef X db b₀ source zero).1 x hx
  have charge:Φ/U=Q:=mul_left_cancel₀ zphase ((mul_div_assoc phase Φ U).symm.trans pr)
  refine ⟨charge,?_⟩
  have norm:H.g x T T=D.a⁻¹^2*H.g x (H.T x) (H.T x):=by
    change H.g x (D.a⁻¹ • H.T x) (D.a⁻¹ • H.T x)=_
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    ring
  have g:=kn_actual_the_true_lapse_strictly_below_one_on_one_stationary_section_pays_the_projective_gap_the_positive_Ernst_real_part_and_all_interpolating_denominators_everywhere_inside_the_original_DOC H D σo os n un la x hx
  have safe:1+H.g x T T≠0:=by rw [norm];simpa only [sub_neg_eq_add] using g.1.ne'
  have nz:U≠0:=fun h=>g.2.1.ne' (congrArg Complex.re h)
  have dn:δ≠0:=(Complex.normSq_pos.mpr nz).ne'
  let R:=knActualOriginalSectionRankCLM T (knActualOriginalSectionPrimitiveCLM (H.g x) T dt δ) δ
  have time:dt T=1:=kn_actual_every_original_DOC_point_reads_the_section_clocks_native_differential_on_the_ADM_time_normalized_genuine_Killing_field_as_exactly_one_before_choosing_any_spatial_atlas H D σ ⟨x,hx⟩ ss
  have a:R T=δ⁻¹ • T:=(kn_actual_the_original_clock_free_finite_face_rank_simultaneously_gives_the_true_shift_covector_and_all_spatial_metric_entries_on_every_tangent_to_the_same_section_without_any_extension_of_its_four_dimensional_stationary_clock (H.g x) T dt δ dn safe time 0 0 (map_zero _) (map_zero _) (actualMetric_symmetry H.g H.lorentz x 0 T)).1
  have timeSlot:met x T T=H.g x T T/δ:=by
    change knActualOriginalSectionTransformedMetricCLM (H.g x) T dt (Complex.normSq (chiAngle U (Real.pi/2))) T T=_
    rw [kn_sZero_actual_angle_uses_U]
    change δ*H.g x (R T) (R T)=_
    rw [a]
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    field_simp [dn]
  have vv:V= -(1-U)/U:=by
    change -(sinAngle (Real.pi/2))*(1-U)/chiAngle U (Real.pi/2)=_
    rw [kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul]
  have er:Er.re= -(H.g x T T)-(D.a⁻¹*D.electric x)^2-(D.a⁻¹*D.magnetic x)^2:=by
    rw [norm]
    change (knActualRawPhysicalMarkedErnst H D x).re=_
    simp only [knActualRawPhysicalMarkedErnst,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,sub_zero,add_zero]
  have twice:(2:ℂ)*U=1-Er:=by dsimp only [U];ring
  have twore (z:ℂ):(2*z).re=(2:ℝ)*z.re:=by norm_num [Complex.mul_re]
  have reg:=congrArg Complex.re twice
  rw [twore,Complex.sub_re,Complex.one_re,er] at reg
  have numer:1-2*U.re+Complex.normSq Φ= -(H.g x T T):=by
    change 1-2*U.re+((D.a⁻¹*D.electric x)*(D.a⁻¹*D.electric x)+(D.a⁻¹*D.magnetic x)*(D.a⁻¹*D.magnetic x))=_
    linarith only [reg]
  have L:=kn_actual_the_original_two_complex_potentials_read_the_old_stationary_norm_divided_by_the_same_denominator U Φ nz
  change (1-2*U.re+Complex.normSq Φ)/δ=(-(-(1-U)/U).re)^2+(-(1-U)/U).im^2+Complex.normSq (Φ/U)-1 at L
  rw [numer,←vv,charge,neg_div,←timeSlot] at L
  rw [Real.sq_sqrt (Complex.normSq_nonneg Q)]
  linarith only [L]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_two_original_ADM_fluxes_and_true_zero_Dirac_Maxwell_field_compute_the_time_time_slot_of_the_physical_transformed_spacetime_everywhere_on_the_DOC_including_the_ergosurface
