import TOD2_C30R_ACTUAL_THE_TRUE_SECTION_CLOCK_AND_ORIENTED_PHYSICAL_HODGE_COMMUTE_WITH_THE_ORIGINAL_STATIONARY_FLOW_AT_ALL_TIMES_THROUGHOUT_THE_DOC_FOR_EVERY_VECTOR_AND_EVERY_INVARIANT_TWO_TENSOR_RAW_M125
import TOD2_FORWARD_KN_ACTUAL_THE_SELECTED_PHYSICAL_DIRAC_BOOK_CAN_RETAIN_ITS_TRUE_NORMAL_TETRAD_BOTH_MARKED_MAXWELL_FIELDS_SHIFT_CURVATURE_AND_IMAGINARY_POTENTIAL_IN_ITS_OWN_ORIGINAL_ROOM_RAW_M116
import TOD2_FORWARD_KN_ACTUAL_EVERY_GENUINE_POSITIVE_ADM_SECTION_BOX_OWNS_ITS_FULL_PHYSICAL_HORIZONTAL_METRIC_AND_REAL_STATIONARY_COLUMN_THROUGHOUT_ITS_NATIVE_CHART_WITHOUT_RESELECTING_THE_ERNST_ROOM_M111
import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_ZERO_SPIN_GAUSS_FRAME_ON_THE_HORIZONTAL_CUT_ITSELF_PAYS_POSITIVITY_OF_EVERY_SPATIAL_DIRECTION_WITHOUT_ANOTHER_SECTION_METRIC_OR_A_SEPARATE_POSITIVITY_INPUT_M88
import TOD2_FORWARD_KN_ACTUAL_THE_STRICT_LAPSE_OF_ONE_ORIGINAL_MAXIMAL_SECTION_PAYS_THE_PROJECTIVE_DENOMINATORS_ON_THE_WHOLE_TRUE_DOC_FOR_EVERY_LATER_HORIZONTAL_GRAPH_AND_NORMALIZATION_M86
import integration_tod3.RecoveryActualOriginalSectionDeterminesTheFullTwoSidedPhysicalClockOrbitChartBeforeAnyModel
import integration_tod3.RecoveryActualOriginalForwardMetricOnTheNativeGraphSuppliesTheHarmonicADMStaticRead
import STATIONARY_GENERATOR_PUSHFORWARD

namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryRotation StationaryTransform StationaryRicci StationaryPrimitive ChartCovariance KNConverse
open EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
local notation "E" => SpaceTimeModel

/-- On a true stationary clock, the component orthogonal to the rank's own time
column is divided by q, not by the norm of T; the formula also holds at a null T. -/
theorem kn_actual_the_same_normalized_section_clock_measures_the_exact_entire_time_covector_defect_of_the_intrinsic_rank_without_dividing_by_the_norm_of_the_stationary_field
    (B:ChartBilinear) (T:E) (dt:E→L[ℝ]ℝ) (d:ℝ)
    (dn:d≠0) (qn:1+B T T≠0) (clock:dt T=1):
    let G:=knActualOriginalSectionTransformedMetricCLM B T dt d
    G T T=B T T/d ∧ ∀v:E,(1+B T T)*(G T v-G T T*dt v)=B T v-B T T*dt v:=by
  intro G
  let w:=knActualOriginalSectionPrimitiveCLM B T dt d
  let J:=knActualOriginalSectionRankCLM T w d
  have wt:w T=1-d:=by
    change -(d/(1+B T T))*B T T+(1-d/(1+B T T))*dt T=1-d
    rw [clock]
    field_simp [qn]; ring
  have jt:J T=d⁻¹ • T:=by
    change T+(d⁻¹*w T) • T=d⁻¹ • T
    rw [wt]
    calc
      T+(d⁻¹*(1-d)) • T=(1+d⁻¹*(1-d)) • T:=by rw [add_smul,one_smul]
      _=d⁻¹ • T:=by congr 1;field_simp [dn]; ring
  have expanded(v:E):G T v=B T v+d⁻¹*w v*B T T:=by
    change d*B (J T) (J v)=_
    rw [jt]
    change d*(B (d⁻¹ • T) (v+(d⁻¹*w v) • T))=_
    simp only [map_add,map_smul,smul_apply,smul_eq_mul]
    field_simp [dn]
  have tt:G T T=B T T/d:=by
    rw [expanded,wt]
    field_simp [dn]; ring
  refine ⟨tt,?_⟩
  intro v
  rw [tt,expanded]
  change (1+B T T)*(B T v+d⁻¹*(-(d/(1+B T T))*B T v+(1-d/(1+B T T))*dt v)*B T T-B T T/d*dt v)=_
  field_simp [dn,qn]; ring

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- C30R §9: the vanishing of the physical shift in the *one real measured*
Dirac frame over every orbit makes the original and the transformed metrics
strictly static throughout the original DOC. The same real zero-clock section
and every one of its time translates are orthogonal for both metrics. -/
theorem kn_actual_the_zero_shift_read_in_one_genuine_physical_Dirac_frame_per_orbit_makes_the_original_and_transformed_Killing_fields_strictly_timelike_on_the_whole_true_DOC_with_identical_orthogonal_clock_hyperplanes
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os:∀q,H.actualOrbitProjection (σo q)=q) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ:ℝ)
    (S₀:OrbitSpace H.flow H.outside→ActualPairSlot) (K:OrbitSpace H.flow H.outside→M3)
    (Ef X db:OrbitSpace H.flow H.outside→V3) (b:OrbitSpace H.flow H.outside→ℝ)
    (source:∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (S₀ q) (K q) (Ef q) (X q) (db q) (b q))
    (xz:∀q,X q=0):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let cl:=actualRecoveryOriginalSectionClock H D σ
    let dt:((z:M)→TVec z→L[ℝ]ℝ):=fun z=>mfderiv STModel RModel cl z
    let T:=fun z:M=>D.a⁻¹ • H.T z
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    ∀x∈H.outside,H.g x (H.T x) (H.T x)<0 ∧ H.g x (T x) (T x)<0 ∧ met x (T x) (T x)<0 ∧
      ∀v:TVec x,H.g x (T x) v=H.g x (T x) (T x)*dt x v ∧
        met x (T x) v=met x (T x) (T x)*dt x v ∧
        (H.g x (H.T x) v=0 ↔ dt x v=0) ∧ (met x (T x) v=0 ↔ dt x v=0):=by
  classical
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro cl dt T met ss ce ci
  let α:=D.a⁻¹
  let δ:=fun x:M=>Complex.normSq (chiAngle ((1-knActualRawPhysicalMarkedErnst H D x)/2) (Real.pi/2))
  have αp:0<α:=inv_pos.mpr D.a0
  have intrinsic(x:M)(hx:x∈H.outside):0<δ x ∧ 0<1+H.g x (T x) (T x) ∧
      met x (T x) (T x)=H.g x (T x) (T x)/δ x ∧
      ∀v:TVec x,(1+H.g x (T x) (T x))*(met x (T x) v-met x (T x) (T x)*dt x v)=
        H.g x (T x) v-H.g x (T x) (T x)*dt x v:=by
    obtain ⟨gap,u,_,_⟩:=kn_actual_the_true_lapse_strictly_below_one_on_one_stationary_section_pays_the_projective_gap_the_positive_Ernst_real_part_and_all_interpolating_denominators_everywhere_inside_the_original_DOC H D σo os n un la x hx
    have dp:0<δ x:=by
      change 0<Complex.normSq (chiAngle _ (Real.pi/2))
      rw [kn_sZero_actual_angle_uses_U]
      apply Complex.normSq_pos.mpr
      intro bad
      rw [bad] at u
      exact (lt_irrefl 0) u
    have qp:0<1+H.g x (T x) (T x):=by
      change 0<1- -(α^2*H.g x (H.T x) (H.T x)) at gap
      change 0<1+H.g x (α • H.T x) (α • H.T x)
      rw [(H.g x (α • H.T x)).map_smul,(H.g x).map_smul]
      change 0<1+α*(α*H.g x (H.T x) (H.T x))
      nlinarith only [gap]
    have ct:=actual_recovery_original_normalized_section_clock_differential_is_one_before_ANY_model H D σ ss ⟨x,hx⟩
    exact ⟨dp,qp,kn_actual_the_same_normalized_section_clock_measures_the_exact_entire_time_covector_defect_of_the_intrinsic_rank_without_dividing_by_the_norm_of_the_stationary_field (H.g x) (T x) (dt x) (δ x) dp.ne' qp.ne' ct⟩
  have onSection(q:OrbitSpace H.flow H.outside):
      H.g (σ q).val (T (σ q).val) (T (σ q).val)<0 ∧
        ∀v:TVec (σ q).val,H.g (σ q).val (T (σ q).val) v=H.g (σ q).val (T (σ q).val) (T (σ q).val)*dt (σ q).val v:=by
    let e:=C.chart q
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun z:E=>(restMassActualProductChartRead W e α z).val
    let y:=restTimeWrittenSlice 0 (e q)
    let A:=mfderiv NativeSpaceTimeModel STModel s y
    have clock:cl (σ q).val=0:=by
      have h:cl (σ q).val=D.a*((D.product.symm (σ q)).1-(D.product.symm (σ (H.actualOrbitProjection (σ q)))).1):=
        actual_recovery_extended_DOC_read_on_its_physical_source H _ _ (σ q)
      rw [sec,sub_self,mul_zero] at h
      exact h
    have addr:=actual_recovery_a_genuine_smooth_section_produces_all_four_real_coordinate_directions_at_every_original_point H D σ C (σ q)
    dsimp only at addr
    rw [sec q] at addr
    obtain ⟨same,yr,proj,_,_,onto,_⟩:=addr ss (ce q) (ci q)
    change actualRecoveryOriginalSectionClock H D σ (σ q).val=0 at clock
    rw [clock] at yr
    rw [yr] at same proj onto
    change s y=(σ q).val at same
    change Surjective A at onto
    let H':=knActualInputAtPositiveMarkedStationaryClock H α αp
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α αp H.R
    let pt:H'.outside:=⟨(σ q).val,reg.symm ▸ (σ q).property⟩
    obtain ⟨P,_,rd,yin,rot,safe,_,marks⟩:=source q
    let U:=originalU (knActualRawPhysicalMarkedErnst H D∘s)
    let den:=registeredAngleD U (Real.pi/2)
    let G:=registeredAngleMetric P.metric U (fun _=>actualRecoveryNativeGaugeFromOldMetric P.metric den) (Real.pi/2)
    let J:=knActualNativeHorizontalSpinTetrad G y
    let L:=actualRecoveryNativeSpatialFrameBlock J
    let Xn:=actualRecoveryTrueProductShift G y
    let N:=restMassTrueGraphLapse G y
    obtain ⟨jp,gram,horiz,_,_,_,_,sx,_,_,_,_,_,_,_⟩:=marks
    have jp':0<(1:ℝ)*J.det:=by simpa only [one_mul] using jp
    have lu:IsUnit L.det:=actual_recovery_a_genuine_adapted_frame_restricts_to_an_invertible_spatial_coframe J 1 jp' horiz
    have vx:Xn.ofLp=0:=by
      calc
        Xn.ofLp=L *ᵥ (L⁻¹ *ᵥ Xn.ofLp):=by rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ lu,Matrix.one_mulVec]
        _=0:=by rw [←sx,xz q,Matrix.mulVec_zero]
    have x0:Xn=0:=PiLp.ext fun i=>congrFun vx i
    have pos:∀u:Ix3→ℝ,u≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G y) u:=
      (kn_actual_the_genuine_horizontal_four_frame_already_makes_the_true_spatial_metric_positive_in_every_direction_with_no_extra_normalization_hypothesis G y J 1 gram jp' horiz).2
    obtain ⟨conn,lor,sy,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart _ _ _ _ _ _ rot safe y yin pos
    have np:0<N:=(rest_mass_true_graph_normal_really_future_and_unit G y conn lor
      (rest_mass_actual_spacelike_written_block_has_adapted_frame G y conn lor sy pos).1).1
    have s0:actualRecoveryTrueSpatialPart (eAxis 0)=0:=by
      apply PiLp.ext
      intro i
      change (if i.succ=(0:Ix4) then (1:ℝ) else 0)=0
      simp
    have t0:(eAxis 0) 0=1:=by change (if (0:Ix4)=0 then (1:ℝ) else 0)=1;simp
    have time(v:E):chartB G y (eAxis 0) v= -N^2*v 0:=by
      have h:=actual_recovery_forward_true_product_same_registered_metric_all_vectors G y conn lor sy pos (eAxis 0) v
      change chartB G y (eAxis 0) v= -N^2*(eAxis 0) 0*v 0+
        endMatrixPair _ (actualRecoveryTrueSpatialPart (eAxis 0)+(eAxis 0) 0 • Xn) (actualRecoveryTrueSpatialPart v+v 0 • Xn) at h
      rw [x0,s0,t0] at h
      simpa [endMatrixPair] using h
    obtain ⟨tC,rank,_⟩:=kn_actual_every_supplied_genuine_ADM_actual_section_room_with_the_actual_read_map_itself_owns_the_full_horizontal_metric_and_stationary_time_column_on_its_native_chart H D σ e ss (ce q) (ci q) pt P rd safe y ⟨yin,proj⟩
    change A (eAxis 0)=T (s y) at tC
    change restMassActualNativeSpacetimeTensorPull s met y=G y at rank
    have cr:=kn_actual_every_actual_sheared_Killing_section_chart_on_its_whole_target_reads_its_true_physical_clock_and_all_four_jets_without_a_preferred_chart_label H D σ e y ss (ci q) proj
    have val(v:TVec (s y)):met (s y) (T (s y)) v= -N^2*dt (s y) v:=by
      obtain ⟨u₀,hu₀⟩:=onto v
      let u:E:=u₀
      have hu:A u=v:=hu₀
      have cp:chartB (restMassActualNativeSpacetimeTensorPull s met) y (eAxis 0) u=chartB G y (eAxis 0) u:=by
        rw [chartB_eval (restMassActualNativeSpacetimeTensorPull s met) y (eAxis 0) u,chartB_eval G y (eAxis 0) u,rank]
      have rr:=actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings met s y (eAxis 0) u
      change chartB (restMassActualNativeSpacetimeTensorPull s met) y (eAxis 0) u=met (s y) (A (eAxis 0)) (A u) at rr
      have du:dt (s y) (A u)=u 0:=cr.2.2 u
      rw [tC,hu] at rr
      rw [hu] at du
      exact rr.symm.trans (cp.trans ((time u).trans (congrArg (fun z:ℝ=> -N^2*z) du.symm)))
    have live:s y∈H.outside:=same.symm ▸ (σ q).property
    have cT:dt (s y) (T (s y))=1:=actual_recovery_original_normalized_section_clock_differential_is_one_before_ANY_model H D σ ss ⟨s y,live⟩
    have tt:met (s y) (T (s y)) (T (s y))= -N^2:=by simpa only [cT,mul_one] using val (T (s y))
    obtain ⟨dp,_,norm,defect⟩:=intrinsic (s y) live
    have old:H.g (s y) (T (s y)) (T (s y))<0:=by
      by_contra! bad
      have good:=div_nonneg bad dp.le
      rw [←norm,tt] at good
      exact (not_lt_of_ge good) (neg_lt_zero.mpr (sq_pos_of_pos np))
    let good:M→Prop:=fun z=>H.g z (T z) (T z)<0 ∧ ∀v:TVec z,H.g z (T z) v=H.g z (T z) (T z)*dt z v
    have got:good (s y):=by
      refine ⟨old,?_⟩
      intro v
      have h:=defect v
      rw [tt,val v,sub_self,mul_zero] at h
      exact sub_eq_zero.mp h.symm
    exact (congrArg good same).mp got
  intro x hx
  let z:H.actualOutsideOpen:=⟨x,hx⟩
  let w:=D.product.symm z
  let a:=σ w.2
  let d:=D.product.symm a
  let t:=d.1-w.1
  have dp:d.2=w.2:=by
    have o:=D.orbit d.1 d.2
    have e:D.product (d.1,d.2)=a:=D.product.apply_symm_apply a
    rw [e] at o
    exact o.symm.trans (sec w.2)
  have read(v:H.actualOutsideOpen):v.val=H.flow.eval (D.product.symm v).1 (D.product (0,(D.product.symm v).2)).val:=
    (congrArg Subtype.val (D.product.apply_symm_apply v)).symm.trans (D.flow _ _)
  have reach:H.flow.eval t x=a.val:=by
    have h1:x=H.flow.eval w.1 (D.product (0,w.2)).val:=read z
    have h2:a.val=H.flow.eval d.1 (D.product (0,d.2)).val:=read a
    rw [dp] at h2
    change H.flow.eval (d.1-w.1) x=a.val
    rw [h1,←H.flow.add,sub_add_cancel]
    exact h2.symm
  let l:=mfderiv STModel STModel (H.flow.eval t) x
  let k:=H.flow.eval t x
  have push:l (T x)=T k:=by
    change l (α • H.T x)=α • H.T k
    rw [l.map_smul]
    exact congrArg (fun h:TVec k=>α • h) (stationaryGenerator_pushforward H.flow H.T H.complete_generator t x ((H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp)))
  have one(v:TVec x):H.g x (T x) v=H.g k (T k) (l v):=by
    rw [←push]
    exact (H.metric_stationary t).2 x _ _
  have gtt:H.g x (T x) (T x)=H.g k (T k) (T k):=(one (T x)).trans (congrArg (fun b:TVec k=>H.g k (T k) b) push)
  let good:M→Prop:=fun h=>H.g h (T h) (T h)<0 ∧ ∀v:TVec h,H.g h (T h) v=H.g h (T h) (T h)*dt h v
  have there:good k:=(congrArg good reach).mpr (onSection w.2)
  have old:H.g x (T x) (T x)<0:=gtt.trans_lt there.1
  have o(v:TVec x):H.g x (T x) v=H.g x (T x) (T x)*dt x v:=by
    have c:dt k (l v)=dt x v:=kn_actual_for_every_true_stationary_time_translation_of_the_original_DOC_the_covector_of_the_normalized_clock_of_the_same_section_pulls_back_to_itself_on_every_physical_tangent H D σ z t ss v
    exact (one v).trans ((there.2 _).trans (by rw [gtt,c]))
  obtain ⟨dpos,qpos,norm,defect⟩:=intrinsic x hx
  have negT:met x (T x) (T x)<0:=norm.trans_lt (div_neg_of_neg_of_pos old dpos)
  have original:H.g x (H.T x) (H.T x)<0:=by
    change H.g x (α • H.T x) (α • H.T x)<0 at old
    rw [(H.g x (α • H.T x)).map_smul,(H.g x).map_smul] at old
    change α*(α*H.g x (H.T x) (H.T x))<0 at old
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg αp.le (mul_nonneg αp.le hn))) old
  refine ⟨original,old,negT,?_⟩
  intro v
  have residual:=defect v
  rw [o v,sub_self] at residual
  have m:met x (T x) v=met x (T x) (T x)*dt x v:=
    sub_eq_zero.mp ((mul_eq_zero.mp residual).resolve_left qpos.ne')
  have scalar:H.g x (T x) v=α*H.g x (H.T x) v:=by
    change H.g x (α • H.T x) v=_
    rw [(H.g x).map_smul];rfl
  have ker:H.g x (H.T x) v=0 ↔ dt x v=0:=by
    constructor
    · intro h
      have zero:H.g x (T x) (T x)*dt x v=0:=by rw [←o v,scalar,h,mul_zero]
      exact (mul_eq_zero.mp zero).resolve_left old.ne
    · intro h
      have zero:α*H.g x (H.T x) v=0:=by rw [←scalar,o v,h,mul_zero]
      exact (mul_eq_zero.mp zero).resolve_left αp.ne'
  exact ⟨o v,m,ker,by rw [m,mul_eq_zero];simp only [negT.ne,false_or]⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_normalized_section_clock_measures_the_exact_entire_time_covector_defect_of_the_intrinsic_rank_without_dividing_by_the_norm_of_the_stationary_field
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_zero_shift_read_in_one_genuine_physical_Dirac_frame_per_orbit_makes_the_original_and_transformed_Killing_fields_strictly_timelike_on_the_whole_true_DOC_with_identical_orthogonal_clock_hyperplanes
