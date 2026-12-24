import TOD2_C30R_ACTUAL_THE_ORIGINAL_KOMAR_TWO_FORM_AND_ITS_PHYSICAL_HODGE_ARE_STATIONARY_AT_ALL_REAL_TIMES_BECAUSE_THE_TRUE_ONE_FORM_DUAL_TO_THE_ACTUAL_GENERATOR_PULLS_BACK_TO_ITSELF_RAW_M132
import TOD2_C30R_ACTUAL_ONE_GENUINE_DIRAC_ATLAS_AND_THE_REGISTERED_ZERO_FIRST_ELECTRIC_AND_MAGNETIC_ROWS_GIVE_THE_ENTIRE_PHYSICAL_FIRST_FIELD_ON_EVER_HCC9C201248_M141
import TOD2_FORWARD_KN_ACTUAL_THE_FIRST_CHARGE_ROTATED_SPACETIME_TWO_FORM_IS_CONSTRUCTED_ON_THE_ORIGINAL_MANIFOLD_WITH_ITS_TRUE_SECOND_FIELD_AND_RAW_POTENTIAL_AND_NOT_PASSED_IN_AS_A_GAUSS_SLOT_M93
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 ChartCovariance SpinEnd SpinClifford RestHarmonic StationaryTransform StationaryRotation PairedGeometry
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4900000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def KnActualOriginalDOCPhysicalTensorInvariant (H:ClassificationInput (M:=M) (S:=S)) (A:MetricField M):Prop:=
  ∀(t:ℝ)(x:M),x∈H.outside→∀u v:TVec x,
    A (H.flow.eval t x) (mfderiv STModel STModel (H.flow.eval t) x u) (mfderiv STModel STModel (H.flow.eval t) x v)=A x u v

theorem kn_actual_the_horizontal_rank_built_with_the_real_section_clock_original_metric_and_physical_stationary_vector_carries_an_invariant_complex_spacetime_form_to_an_invariant_physical_form_before_any_null_or_spin_reduction
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (R I:MetricField M) (w:M→ℂ)
    (r:KnActualOriginalDOCPhysicalTensorInvariant H R) (i:KnActualOriginalDOCPhysicalTensorInvariant H I)
    (weight:∀(t:ℝ)(x:M),x∈H.outside→w (H.flow.eval t x)=w x):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let Z:=knActualComplexPhysicalHorizontalRankAt H D σ R I w
    ContMDiff CutModel STModel ∞ σ→KnActualOriginalDOCPhysicalTensorInvariant H (fun x=>(Z x).1) ∧ KnActualOriginalDOCPhysicalTensorInvariant H (fun x=>(Z x).2):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro Z ss
  let U:=fun x:M=>(1-knActualRawPhysicalMarkedErnst H D x)/2
  let δ:=fun x=>Complex.normSq (chiAngle (U x) (Real.pi/2))
  let T:=fun x:M=>D.a⁻¹ • H.T x
  let dt:(x:M)→TVec x→L[ℝ]ℝ:=fun x=>mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
  let E₀:=fun x=>knActualOriginalSectionPrimitiveCLM (H.g x) (T x) (dt x) (δ x)
  let A:=fun x=>knActualOriginalSectionRankCLM (T x) (E₀ x) (δ x)
  have together(t:ℝ)(x:M)(hx:x∈H.outside)(u v:TVec x):
      let y:=H.flow.eval t x
      let J:=mfderiv STModel STModel (H.flow.eval t) x
      (Z y).1 (J u) (J v)=(Z x).1 u v ∧ (Z y).2 (J u) (J v)=(Z x).2 u v:=by
    intro y J
    have dd:δ y=δ x:=congrArg (fun a:ℂ=>Complex.normSq (chiAngle ((1-a)/2) (Real.pi/2))) (kn_actual_the_actual_marked_ernst_is_constant_along_the_very_same_original_Killing_flow H D x hx t)
    have jt:J (T x)=T y:=by
      change J (D.a⁻¹ • H.T x)=D.a⁻¹ • H.T y
      rw [map_smul]
      exact congrArg (fun k:TVec y=>D.a⁻¹ • k) (stationaryGenerator_pushforward H.flow H.T H.complete_generator t x ((H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp)))
    have gt(z:TVec x):H.g y (T y) (J z)=H.g x (T x) z:=by rw [←jt];exact ((H.metric_stationary t).2 x _ _).symm
    have norm:H.g y (T y) (T y)=H.g x (T x) (T x):=by simpa only [jt] using gt (T x)
    have clk(z:TVec x):dt y (J z)=dt x z:=kn_actual_for_every_true_stationary_time_translation_of_the_original_DOC_the_covector_of_the_normalized_clock_of_the_same_section_pulls_back_to_itself_on_every_physical_tangent H D σ ⟨x,hx⟩ t ss z
    have ej(z:TVec x):E₀ y (J z)=E₀ x z:=by
      change -(δ y/(1+H.g y (T y) (T y)))*H.g y (T y) (J z)+(1-δ y/(1+H.g y (T y) (T y)))*dt y (J z)=_
      rw [dd,norm,gt,clk]; rfl
    have aj(z:TVec x):A y (J z)=J (A x z):=by
      change J z+((δ y)⁻¹*E₀ y (J z)) • T y=J (z+((δ x)⁻¹*E₀ x z) • T x)
      rw [map_add,map_smul,jt,ej,dd]
    have rr:R y (A y (J u)) (A y (J v))=R x (A x u) (A x v):=by rw [aj,aj];exact r t x hx _ _
    have ii:I y (A y (J u)) (A y (J v))=I x (A x u) (A x v):=by rw [aj,aj];exact i t x hx _ _
    have ww:w y=w x:=weight t x hx
    constructor
    · change (w y).re*R y (A y (J u)) (A y (J v))-(w y).im*I y (A y (J u)) (A y (J v))=_
      rw [ww,rr,ii]; rfl
    · change (w y).im*R y (A y (J u)) (A y (J v))+(w y).re*I y (A y (J u)) (A y (J v))=_
      rw [ww,rr,ii]; rfl
  exact ⟨fun t x hx u v=>(together t x hx u v).1,fun t x hx u v=>(together t x hx u v).2⟩

theorem kn_actual_the_real_section_clock_and_the_original_four_physical_source_forms_force_both_global_projectively_rotated_Maxwell_fields_to_be_stationary_in_their_two_real_parts_on_the_entire_original_DOC
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (θ:ℝ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let F₁:=knActualGlobalOriginalHorizontalFirstFieldAt H D σ θ
    let F₂:=knActualGlobalOriginalHorizontalSecondFieldAt H D σ
    ContMDiff CutModel STModel ∞ σ →
    (KnActualOriginalDOCPhysicalTensorInvariant H (fun z=>(F₁ z).1) ∧ KnActualOriginalDOCPhysicalTensorInvariant H (fun z=>(F₁ z).2)) ∧
    (KnActualOriginalDOCPhysicalTensorInvariant H (fun z=>(F₂ z).1) ∧ KnActualOriginalDOCPhysicalTensorInvariant H (fun z=>(F₂ z).2)):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro F₁ F₂ ss
  let α:=D.a⁻¹
  let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
  let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
  let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
  let T:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
  let B:=actualOrientedDual D.orientation H.g T
  let Q:=Complex.mk (Real.cos θ) (Real.sin θ)
  let U:=fun z:M=>(1-knActualRawPhysicalMarkedErnst H D z)/2
  let a:=fun z:M=>α*D.electric z
  let b:=fun z:M=>α*D.magnetic z
  let R:=knActualPhysicalCorrectedRealTwo H' o a b
  let I:=actualCorrectedTwistTwo H' o a b
  let K:=actualOriginalKillingTensor H'
  let K₀:=actualOriginalKillingTensor H
  let M₀:=actualOrientedDual D.orientation H.g H.F
  let Kd:=actualOrientedDual o H'.g K
  have er(t:ℝ)(x:M)(hx:x∈H.outside):U (H.flow.eval t x)=U x:=congrArg (fun z:ℂ=>(1-z)/2) (kn_actual_the_actual_marked_ernst_is_constant_along_the_very_same_original_Killing_flow H D x hx t)
  have positive(t:ℝ)(x:M)(hx:x∈H.outside):a (H.flow.eval t x)=a x ∧ b (H.flow.eval t x)=b x:=by
    have e:=D.potentialsStationary x hx t
    exact ⟨congrArg (fun c:ℝ=>α*c) e.1,congrArg (fun c:ℝ=>α*c) e.2⟩
  have raw:KnActualOriginalDOCPhysicalTensorInvariant H H.F:=fun t x _ u v=>((H.field_stationary t).2 x u v).symm
  have dual:KnActualOriginalDOCPhysicalTensorInvariant H M₀:=kn_actual_the_original_stationary_flow_preserves_the_genuine_oriented_spacetime_Hodge_dual_of_every_source_two_tensor_invariant_on_the_actual_DOC_at_all_real_times_and_on_all_physical_tangents H D.orientation H.F raw
  have rt:KnActualOriginalDOCPhysicalTensorInvariant H T:=by
    intro t x hx u v
    let z:=H.flow.eval t x
    let J:=mfderiv STModel STModel (H.flow.eval t) x
    change Real.cos θ*H.F z (J u) (J v)+(-Real.sin θ)*M₀ z (J u) (J v)=_
    rw [raw t x hx u v,dual t x hx u v]; rfl
  have bt:KnActualOriginalDOCPhysicalTensorInvariant H B:=kn_actual_the_original_stationary_flow_preserves_the_genuine_oriented_spacetime_Hodge_dual_of_every_source_two_tensor_invariant_on_the_actual_DOC_at_all_real_times_and_on_all_physical_tangents H D.orientation T rt
  have ho:∀z:M,K z=α • K₀ z:=kn_actual_retiming_the_true_stationary_field_retains_the_exact_linear_factor_in_the_genuine_spacetime_exterior_of_its_metric_covector H α
  have k0:=(kn_actual_the_physical_stationary_metric_and_its_actual_generator_make_their_own_original_Komar_curvature_and_its_oriented_Hodge_dual_stationary_under_the_full_true_flow_on_all_genuine_DOC_tangents H D.orientation).1
  have ki:KnActualOriginalDOCPhysicalTensorInvariant H K:=by
    intro t x _ u v
    rw [ho,ho]
    exact congrArg (fun a:ℝ=>α*a) (k0 t x u v)
  have kd:KnActualOriginalDOCPhysicalTensorInvariant H Kd:=kn_actual_the_original_stationary_flow_preserves_the_genuine_oriented_spacetime_Hodge_dual_of_every_source_two_tensor_invariant_on_the_actual_DOC_at_all_real_times_and_on_all_physical_tangents H D.orientation K ki
  have ri:KnActualOriginalDOCPhysicalTensorInvariant H R:=by
    intro t x hx u v
    let z:=H.flow.eval t x
    let J:=mfderiv STModel STModel (H.flow.eval t) x
    change K z (J u) (J v)-2*(a z*H.F z (J u) (J v)+b z*M₀ z (J u) (J v))=_
    rw [ki t x hx u v,raw t x hx u v,dual t x hx u v,(positive t x hx).1,(positive t x hx).2]; rfl
  have ii:KnActualOriginalDOCPhysicalTensorInvariant H I:=by
    intro t x hx u v
    let z:=H.flow.eval t x
    let J:=mfderiv STModel STModel (H.flow.eval t) x
    change Kd z (J u) (J v)-2*(a z*M₀ z (J u) (J v)-b z*H.F z (J u) (J v))=_
    rw [kd t x hx u v,raw t x hx u v,dual t x hx u v,(positive t x hx).1,(positive t x hx).2]; rfl
  have s2:KnActualOriginalDOCPhysicalTensorInvariant H (fun z=>(F₂ z).1) ∧ KnActualOriginalDOCPhysicalTensorInvariant H (fun z=>(F₂ z).2):=
    kn_actual_the_horizontal_rank_built_with_the_real_section_clock_original_metric_and_physical_stationary_vector_carries_an_invariant_complex_spacetime_form_to_an_invariant_physical_form_before_any_null_or_spin_reduction H D σ R I (fun z=> -(star (U z)/(2*U z))) ri ii (fun t x hx=>congrArg (fun c:ℂ=> -(star c/(2*c))) (er t x hx)) ss
  let Y:=knActualComplexPhysicalHorizontalRankAt H D σ T B (fun z=>star (U z))
  have s1:KnActualOriginalDOCPhysicalTensorInvariant H (fun z=>(Y z).1) ∧ KnActualOriginalDOCPhysicalTensorInvariant H (fun z=>(Y z).2):=
    kn_actual_the_horizontal_rank_built_with_the_real_section_clock_original_metric_and_physical_stationary_vector_carries_an_invariant_complex_spacetime_form_to_an_invariant_physical_form_before_any_null_or_spin_reduction H D σ T B (fun z=>star (U z)) rt bt (fun t x hx=>congrArg star (er t x hx)) ss
  let co:=fun z:M=> -(Q*knActualOriginalCoulombPotentialAt H D z)
  have cI(t:ℝ)(x:M)(hx:x∈H.outside):co (H.flow.eval t x)=co x:=by
    change -(Q*Complex.mk (a (H.flow.eval t x)) (b (H.flow.eval t x)))= -(Q*Complex.mk (a x) (b x))
    rw [(positive t x hx).1,(positive t x hx).2]
  refine ⟨⟨?_,?_⟩,s2⟩ <;> intro t x hx u v
  · let z:=H.flow.eval t x
    let J:=mfderiv STModel STModel (H.flow.eval t) x
    change (Y z).1 (J u) (J v)+(co z).re*(F₂ z).1 (J u) (J v)-(co z).im*(F₂ z).2 (J u) (J v)=_
    exact congrArg₂ (fun a b:ℝ=>a-b)
      (congrArg₂ (fun a b:ℝ=>a+b) (s1.1 t x hx u v)
        (congrArg₂ (fun a b:ℝ=>a*b) (congrArg Complex.re (cI t x hx)) (s2.1 t x hx u v)))
      (congrArg₂ (fun a b:ℝ=>a*b) (congrArg Complex.im (cI t x hx)) (s2.2 t x hx u v))
  · let z:=H.flow.eval t x
    let J:=mfderiv STModel STModel (H.flow.eval t) x
    change (Y z).2 (J u) (J v)+(co z).im*(F₂ z).1 (J u) (J v)+(co z).re*(F₂ z).2 (J u) (J v)=_
    exact congrArg₂ (fun a b:ℝ=>a+b)
      (congrArg₂ (fun a b:ℝ=>a+b) (s1.2 t x hx u v)
        (congrArg₂ (fun a b:ℝ=>a*b) (congrArg Complex.im (cI t x hx)) (s2.1 t x hx u v)))
      (congrArg₂ (fun a b:ℝ=>a*b) (congrArg Complex.re (cI t x hx)) (s2.2 t x hx u v))

theorem kn_actual_any_invariant_physical_tensor_on_the_original_DOC_vanishing_on_a_single_section_of_its_genuine_orbit_quotient_vanishes_everywhere_without_any_stationary_norm_or_nonnull_assumption
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (B:MetricField M) (stat:KnActualOriginalDOCPhysicalTensorInvariant H B) (h:∀q,B (σ q).val=0):
    ∀x∈H.outside,B x=0:=by
  intro x hx
  let z:H.actualOutsideOpen:=⟨x,hx⟩
  let w:=D.product.symm z
  let a:=σ w.2
  let d:=D.product.symm a
  have dp:d.2=w.2:=by
    have o:=D.orbit d.1 d.2
    have hda:D.product (d.1,d.2)=a:=D.product.apply_symm_apply a
    rw [hda] at o
    exact o.symm.trans (sec w.2)
  have read(Dp:H.actualOutsideOpen):Dp.val=H.flow.eval (D.product.symm Dp).1 (D.product (0,(D.product.symm Dp).2)).val:=
    (congrArg Subtype.val (D.product.apply_symm_apply Dp)).symm.trans (D.flow _ _)
  have back:H.flow.eval (d.1-w.1) x=a.val:=by
    have h1:x=H.flow.eval w.1 (D.product (0,w.2)).val:=read z
    have h2:a.val=H.flow.eval d.1 (D.product (0,d.2)).val:=read a
    rw [dp] at h2
    rw [h1,←H.flow.add,sub_add_cancel]
    exact h2.symm
  ext u v
  have j:=stat (d.1-w.1) x hx u v
  have atZero:B (H.flow.eval (d.1-w.1) x)=0:= (congrArg (fun b:M=>B b=0) back).mpr (h w.2)
  rw [atZero] at j
  exact j.symm

theorem kn_actual_zero_first_electric_and_magnetic_measurements_in_the_single_genuine_oriented_Dirac_room_over_each_original_orbit_force_the_entire_global_complex_first_field_to_vanish_on_all_original_DOC_events_even_where_the_stationary_Killing_field_is_null
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (θ:ℝ) (slots:OrbitSpace H.flow H.outside→ActualPairSlot) (K:OrbitSpace H.flow H.outside→M3)
    (E₁ X db:OrbitSpace H.flow H.outside→V3) (β:OrbitSpace H.flow H.outside→ℝ)
    (source:∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (slots q) (K q) (E₁ q) (X q) (db q) (β q))
    (zero:∀q,(slots q).E₁=0 ∧ (slots q).B₁=0):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let F:=knActualGlobalOriginalHorizontalFirstFieldAt H D σ θ
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀x∈H.outside,(F x).1=0 ∧ (F x).2=0) ∧
    ∀(a:E→M)(z:E),a z∈H.outside→actualRecoveryNativeOriginalComplexTensor a (fun x=>(F x).1) (fun x=>(F x).2) z=0:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro F ss ec ei
  have onSection(q:OrbitSpace H.flow H.outside): (F (σ q).val).1=0 ∧ (F (σ q).val).2=0:=by
    obtain ⟨r,i,_⟩:=kn_actual_the_same_two_zero_first_electromagnetic_slots_at_a_true_original_Dirac_mark_identify_both_global_horizontal_first_tensors_as_zero_on_all_physical_tangents_at_the_section_event_and_in_any_other_native_spacetime_chart_through_it H D σ sec C orient θ q (slots q) (K q) (E₁ q) (X q) (db q) (β q) (source q) (zero q).1 (zero q).2 ss (ec q) (ei q)
    exact ⟨r,i⟩
  have inv:=(kn_actual_the_real_section_clock_and_the_original_four_physical_source_forms_force_both_global_projectively_rotated_Maxwell_fields_to_be_stationary_in_their_two_real_parts_on_the_entire_original_DOC H D σ θ ss).1
  have r:=kn_actual_any_invariant_physical_tensor_on_the_original_DOC_vanishing_on_a_single_section_of_its_genuine_orbit_quotient_vanishes_everywhere_without_any_stationary_norm_or_nonnull_assumption H D σ sec (fun x=>(F x).1) inv.1 (fun q=>(onSection q).1)
  have i:=kn_actual_any_invariant_physical_tensor_on_the_original_DOC_vanishing_on_a_single_section_of_its_genuine_orbit_quotient_vanishes_everywhere_without_any_stationary_norm_or_nonnull_assumption H D σ sec (fun x=>(F x).2) inv.2 (fun q=>(onSection q).2)
  refine ⟨fun x hx=>⟨r x hx,i x hx⟩,?_⟩
  intro a z hz
  funext j k
  apply Complex.ext
  · change (F (a z)).1 _ _=0
    rw [r _ hz]; rfl
  · change (F (a z)).2 _ _=0
    rw [i _ hz]; rfl
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_zero_first_electric_and_magnetic_measurements_in_the_single_genuine_oriented_Dirac_room_over_each_original_orbit_force_the_entire_global_complex_first_field_to_vanish_on_all_original_DOC_events_even_where_the_stationary_Killing_field_is_null
