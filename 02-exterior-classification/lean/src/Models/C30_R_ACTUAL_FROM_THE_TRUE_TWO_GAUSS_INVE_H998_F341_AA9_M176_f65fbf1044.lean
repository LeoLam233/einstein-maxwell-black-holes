import TOD2_C30R_ACTUAL_THE_ORIGINAL_STATIONARY_INPUT_AND_ONE_SMOOTH_TRUE_SECTION_TRANSPORT_BOTH_GLOBAL_TRANSFORMED_MAXWELL_FORMS_AND_ANY_FIRST_FIELD_HCB28516528_M158
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_GOOD_ADM_CUT_AND_TWO_ZERO_FIRST_MAXWELL_COMPONENTS_OF_EACH_ACTUAL_POINT_SLOT_ALONE_FIX_THE_GLOBAL_PHASED_C_HE54B8DCDA6_M120
import TOD2_FORWARD_KN_ACTUAL_THE_STRICT_LAPSE_OF_ONE_ORIGINAL_MAXIMAL_SECTION_PAYS_THE_PROJECTIVE_DENOMINATORS_ON_THE_WHOLE_TRUE_DOC_FOR_EVERY_LATER_HORIZONTAL_GRAPH_AND_NORMALIZATION_M86
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 ChartCovariance RestHarmonic SpinEnd SpinClifford PairedGeometry StationaryTransform KNConverse
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
local notation "E" => SpaceTimeModel

def knActualIntrinsicComplexPairRead (Z:ChartBilinear×ChartBilinear) (u v:E):ℂ:=⟨Z.1 u v,Z.2 u v⟩

theorem kn_actual_evaluating_the_true_two_form_pair_after_complex_addition_is_complex_addition_on_the_same_two_physical_tangents
    (a b:ChartBilinear×ChartBilinear) (c:ℂ) (u v:E):
    knActualIntrinsicComplexPairRead (knActualComplexTwoFormsPlusMultiple a b c) u v=
      knActualIntrinsicComplexPairRead a u v+c*knActualIntrinsicComplexPairRead b u v:=by
  apply Complex.ext
  · change a.1 u v+c.re*b.1 u v-c.im*b.2 u v=(_+_*_:ℂ).re
    rw [Complex.add_re,Complex.mul_re]
    change _=a.1 u v+(c.re*b.1 u v-c.im*b.2 u v)
    ring
  · change a.2 u v+c.im*b.1 u v+c.re*b.2 u v=(_+_*_:ℂ).im
    rw [Complex.add_im,Complex.mul_im]
    change _=a.2 u v+(c.re*b.2 u v+c.im*b.1 u v)
    ring

theorem kn_actual_evaluating_both_real_parts_of_the_physical_horizontal_rank_is_the_single_original_complex_two_form_on_the_two_images_of_the_same_intrinsic_rank
    (a b:ChartBilinear) (J:E→L[ℝ]E) (c:ℂ) (u v:E):
    knActualIntrinsicComplexPairRead (knActualBilinearComplexRankReal a b J c,knActualBilinearComplexRankImag a b J c) u v=
      c*knActualIntrinsicComplexPairRead (a,b) (J u) (J v):=by
  apply Complex.ext
  · change c.re*a (J u) (J v)-c.im*b (J u) (J v)=(_*_:ℂ).re
    rw [Complex.mul_re];rfl
  · change c.im*a (J u) (J v)+c.re*b (J u) (J v)=(_*_:ℂ).im
    rw [Complex.mul_im,add_comm];rfl

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_original_global_Einstein_Maxwell_metric_and_dyonic_Faraday_are_the_genuine_intrinsic_inverse_of_the_same_transformed_metric_and_second_field_on_every_physical_tangent_including_at_null_Killing_events_and_zero_charge
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<D.sameADMMass) (s:ℝ) (sc:D.cutRadius<s) (sp:0<s)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os:∀q,H.actualOrbitProjection (σo q)=q) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (θ:ℝ) (slots:OrbitSpace H.flow H.outside→ActualPairSlot) (K:OrbitSpace H.flow H.outside→M3)
    (E₁ X db:OrbitSpace H.flow H.outside→V3) (b₀:OrbitSpace H.flow H.outside→ℝ)
    (source:∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (slots q) (K q) (E₁ q) (X q) (db q) (b₀ q))
    (zero:∀q,(slots q).E₁=0 ∧ (slots q).B₁=0):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let c:=Complex.mk (Real.cos θ) (Real.sin θ)
    let Z:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    let B:=actualOrientedDual D.orientation H.g Z
    let HR:=knActualPhysicalCorrectedRealTwo H' o (fun z=>α*D.electric z) (fun z=>α*D.magnetic z)
    let HI:=actualCorrectedTwistTwo H' o (fun z=>α*D.electric z) (fun z=>α*D.magnetic z)
    let F₁:=knActualGlobalOriginalHorizontalFirstFieldAt H D σ θ
    let F₂:=knActualGlobalOriginalHorizontalSecondFieldAt H D σ
    let g₀:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let far:=D.A.toPhysicalChart
    let Qe:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation s
    let Qm:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation s
    let Q:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    let β:ℝ:=Real.sqrt (Complex.normSq Q)
    c=restActualChargeNormalizingPhase Q →
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    ∀x∈H.outside,
      let T:E:=α • H.T x
      let U:ℂ:=(1-knActualRawPhysicalMarkedErnst H D x)/2
      let d:=Complex.normSq (chiAngle U (Real.pi/2))
      let dt:E→L[ℝ]ℝ:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
      let w:E→L[ℝ]ℝ:=knActualOriginalSectionPrimitiveCLM (H.g x) T dt d
      let A:E→L[ℝ]E:=knActualOriginalSectionRankCLM T w d
      let V:=fun v:E=>v-w v • T
      0<U.re ∧ d=Complex.normSq U ∧ c*knActualOriginalCoulombPotentialAt H D x=(β:ℂ)*U ∧
      (F₁ x).1=0 ∧ (F₁ x).2=0 ∧ w T=1-d ∧
      (∀v:TVec x,A (V v)=v ∧ V (A v)=v) ∧
      ∀u v:TVec x,
        H.g x u v=d⁻¹*g₀ x (V u) (V v) ∧
        knActualIntrinsicComplexPairRead (Z x,B x) u v=
          -(β:ℂ)/2*knActualIntrinsicComplexPairRead (HR x,HI x) u v ∧
        knActualIntrinsicComplexPairRead (Z x,B x) u v=
          (β:ℂ)*(U/star U)*knActualIntrinsicComplexPairRead (F₂ x) (V u) (V v) ∧
        (β=0→knActualIntrinsicComplexPairRead (Z x,B x) u v=0):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro α H' reg o c Z B HR HI F₁ F₂ g₀ far Qe Qm Q β phase ss ce ci x hx T U d dt w A V
  have gap:=kn_actual_the_true_lapse_strictly_below_one_on_one_stationary_section_pays_the_projective_gap_the_positive_Ernst_real_part_and_all_interpolating_denominators_everywhere_inside_the_original_DOC H D σo os n un la x hx
  have up:0<U.re:=gap.2.1
  have nz:U≠0:=by intro hu;rw [hu] at up;exact (lt_irrefl 0) up
  have uz:star U≠0:=by simpa only [ne_eq,star_eq_zero] using nz
  have norm:d=Complex.normSq U:=congrArg Complex.normSq (kn_sZero_actual_angle_uses_U U)
  have dn:d≠0:=norm.trans_ne (Complex.normSq_pos.mpr nz).ne'
  have q:0<1+H.g x T T:=by
    have j:=gap.1
    change 0<1-(-(α^2*H.g x (H.T x) (H.T x))) at j
    change 0<1+H.g x (α • H.T x) (α • H.T x)
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    nlinarith only [j]
  have clock:dt T=1:=actual_recovery_original_normalized_section_clock_differential_is_one_before_ANY_model H D σ ss ⟨x,hx⟩
  have wT:w T=1-d:=by
    change -(d/(1+H.g x T T))*H.g x T T+(1-d/(1+H.g x T T))*dt T=1-d
    rw [clock,mul_one]
    field_simp [q.ne']
    ring
  have ratio:knActualOriginalChargeRatioAt H D c x=(β:ℂ):=
    (kn_actual_the_two_zero_first_Maxwell_slots_of_the_same_global_unreflected_Dirac_geometry_force_the_entire_phased_physical_charge_to_Ernst_ratio_to_be_its_two_measured_Faraday_fluxes_over_positive_ADM_mass_at_every_original_DOC_event H τ D mp s sc sp θ σ sec C slots K E₁ X db b₀ source zero).2 phase x hx
  have raw:c*knActualOriginalCoulombPotentialAt H D x=(β:ℂ)*U:=(div_eq_iff nz).mp ratio
  have z: (F₁ x).1=0 ∧ (F₁ x).2=0 :=
    (kn_actual_zero_first_electric_and_magnetic_measurements_in_the_single_genuine_oriented_Dirac_room_over_each_original_orbit_force_the_entire_global_complex_first_field_to_vanish_on_all_original_DOC_events_even_where_the_stationary_Killing_field_is_null H D σ sec C orient θ slots K E₁ X db b₀ source zero ss ce ci).1 x hx
  have cancel(v:E):A (V v)=v ∧ V (A v)=v:=by
    have wc:w (V v)=d*w v:=by
      change w (v-w v • T)=d*w v
      rw [w.map_sub,w.map_smul,wT];change w v-w v*(1-d)=_;ring
    have wa:w (A v)=d⁻¹*w v:=by
      change w (v+(d⁻¹*w v) • T)=d⁻¹*w v
      rw [w.map_add,w.map_smul,wT];change w v+(d⁻¹*w v)*(1-d)=_
      field_simp [dn]
      ring
    constructor
    · change v-w v • T+(d⁻¹*w (V v)) • T=v
      rw [wc,←mul_assoc,inv_mul_cancel₀ dn,one_mul,sub_add_cancel]
    · change v+(d⁻¹*w v) • T-w (A v) • T=v
      rw [wa,add_sub_cancel_right]
  refine ⟨up,norm,raw,z.1,z.2,wT,cancel,?_⟩
  intro u v
  have au: A (V u)=u:=(cancel u).1
  have av: A (V v)=v:=(cancel v).1
  let f:=knActualIntrinsicComplexPairRead (Z x,B x) u v
  let h:=knActualIntrinsicComplexPairRead (HR x,HI x) u v
  let k:=knActualIntrinsicComplexPairRead (F₂ x) (V u) (V v)
  have kform:k= -(star U/(2*U))*h:=by
    change knActualIntrinsicComplexPairRead (knActualBilinearComplexRankReal (HR x) (HI x) A _,knActualBilinearComplexRankImag (HR x) (HI x) A _) (V u) (V v)=_
    have rd: k= -(star U/(2*U))*knActualIntrinsicComplexPairRead (HR x,HI x) (A (V u)) (A (V v)):=
      kn_actual_evaluating_both_real_parts_of_the_physical_horizontal_rank_is_the_single_original_complex_two_form_on_the_two_images_of_the_same_intrinsic_rank (HR x) (HI x) A (-(star U/(2*U))) (V u) (V v)
    exact rd.trans (congrArg₂ (fun u v:E=> -(star U/(2*U))*knActualIntrinsicComplexPairRead (HR x,HI x) u v) au av)
  have first:knActualIntrinsicComplexPairRead (F₁ x) (V u) (V v)=0:=by
    change Complex.mk ((F₁ x).1 (V u) (V v)) ((F₁ x).2 (V u) (V v))=0
    rw [z.1,z.2]
    rfl
  have original: star U*f+(-(β:ℂ)*U)*k=0:=by
    change knActualIntrinsicComplexPairRead (knActualComplexTwoFormsPlusMultiple
      (knActualBilinearComplexRankReal (Z x) (B x) A (star U),knActualBilinearComplexRankImag (Z x) (B x) A (star U))
      (F₂ x) (-(c*knActualOriginalCoulombPotentialAt H D x))) (V u) (V v)=0 at first
    let Y:ChartBilinear×ChartBilinear:=(knActualBilinearComplexRankReal (Z x) (B x) A (star U),knActualBilinearComplexRankImag (Z x) (B x) A (star U))
    have plus:knActualIntrinsicComplexPairRead (F₁ x) (V u) (V v)=knActualIntrinsicComplexPairRead Y (V u) (V v)+(-(c*knActualOriginalCoulombPotentialAt H D x))*k:=
      kn_actual_evaluating_the_true_two_form_pair_after_complex_addition_is_complex_addition_on_the_same_two_physical_tangents Y (F₂ x) (-(c*knActualOriginalCoulombPotentialAt H D x)) (V u) (V v)
    have image:knActualIntrinsicComplexPairRead Y (V u) (V v)=star U*f:=
      (kn_actual_evaluating_both_real_parts_of_the_physical_horizontal_rank_is_the_single_original_complex_two_form_on_the_two_images_of_the_same_intrinsic_rank (Z x) (B x) A (star U) (V u) (V v)).trans (congrArg₂ (fun u v:E=>star U*knActualIntrinsicComplexPairRead (Z x,B x) u v) au av)
    have both:star U*f+(-(c*knActualOriginalCoulombPotentialAt H D x))*k=0:= (congrArg (fun t:ℂ=>t+(-(c*knActualOriginalCoulombPotentialAt H D x))*k) image.symm).trans (plus.symm.trans first)
    rw [raw,←neg_mul] at both
    exact both
  have forward:f=(β:ℂ)*(U/star U)*k:=by
    apply mul_left_cancel₀ uz
    calc
      star U*f=(β:ℂ)*U*k:=by linear_combination original
      _=star U*((β:ℂ)*(U/star U)*k):=by field_simp [uz]
  have erase:f= -(β:ℂ)/2*h:=by
    rw [forward,kform]
    field_simp [nz,uz]
  refine ⟨?_,erase,forward,?_⟩
  · change H.g x u v=d⁻¹*(d*H.g x (A (V u)) (A (V v)))
    rw [au,av,←mul_assoc,inv_mul_cancel₀ dn,one_mul]
  · intro bz
    rw [bz] at erase
    simpa only [Complex.ofReal_zero,neg_zero,zero_div,zero_mul] using erase
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_global_Einstein_Maxwell_metric_and_dyonic_Faraday_are_the_genuine_intrinsic_inverse_of_the_same_transformed_metric_and_second_field_on_every_physical_tangent_including_at_null_Killing_events_and_zero_charge
