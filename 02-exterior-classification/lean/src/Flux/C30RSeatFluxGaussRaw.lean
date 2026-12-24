import TOD2_FORWARD_KN_ACTUAL_ON_A_GENUINE_POSITIVE_ERNS_TAIL_OR_COMPACT_INTERIOR_ROOM_THE_FULL_PAIRED_ELECTRIC_SPATIAL_COMPONENTS_CURVATURE_AND_STAT_H6625130CFD_M108
import _native_ldh_flux_15.C30RSeatFluxGaussClock
import TOD2_C30R_ACTUAL_ONE_GENUINE_DIRAC_ATLAS_AND_THE_REGISTERED_ZERO_FIRST_ELECTRIC_AND_MAGNETIC_ROWS_GIVE_THE_ENTIRE_PHYSICAL_FIRST_FIELD_ON_EVER_HCC9C201248_M141
import TOD2_FORWARD_KN_ACTUAL_EVERY_GENUINE_POSITIVE_ADM_SECTION_BOX_OWNS_ITS_FULL_PHYSICAL_HORIZONTAL_METRIC_AND_REAL_STATIONARY_COLUMN_THROUGHOUT_ITS_NATIVE_CHART_WITHOUT_RESELECTING_THE_ERNST_ROOM_M111
import TOD2_FORWARD_KN_ACTUAL_EVERY_SPATIAL_SLOT_OF_BOTH_TRUE_GLOBAL_CHARGE_AND_CURVATURE_FORMS_IN_THE_ORIGINAL_POSITIVE_HORIZONTAL_STATIONARY_ROOM_I_H607331B58D_M106

/-!
The pre-rigidity original Gauss slot may be selected from any one
of the genuine rooms over its native orbit chart. Without erasing
a field, the *entire usable room* reads the same four original
physical tensors and mass: the transformed metric, the real and
imaginary first Maxwell field, and the unintegrated curvature.
The imaginary field is the physical Hodge of this same real field;
it is not an independently extended density.
-/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry
  StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 36000
local notation "E" => SpaceTimeModel

local notation "GMat" => Matrix Ix3 Ix3 ℝ

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_Gauss_every_registered_original_room_of_the_same_G_before_any_zero_cost_has_the_literal_physical_metric_both_first_Maxwell_forms_and_the_same_curvature_and_mass
    (H : ClassificationInput (M:=M) (S:=S)) {τ : ℝ} (D : RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os : ∀q,H.actualOrbitProjection (σo q)=q)
    (no : (q:OrbitSpace H.flow H.outside)→TVec (σo q).val)
    (un : ∀q,H.g (σo q).val (no q) (no q)= -1)
    (lap : ∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (no q))∈Ioo (0:ℝ) 1)
    (C : ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (ori : KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (q : OrbitSpace H.flow H.outside) (θ : ℝ) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let e:=C.chart q
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let pt:H'.outside:=⟨(σ q).val,reg.symm ▸ (σ q).property⟩
    let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let a:=fun x=>α*D.electric x
    let b:=fun x=>α*D.magnetic x
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun z:E=>(restMassActualProductChartRead W e α z).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let Z:=knActualGlobalOriginalHorizontalFirstFieldAt H D σ θ
    let Crab:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ
    ContMDiff CutModel STModel ∞ σ →
    ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    ∀P:ActualAffinePhysicalBox H' pt,P.q=e q→(∀z,(P.read z).val=s z)→
    let Er:=knActualRawPhysicalMarkedErnst H D∘s
    let U:=originalU Er
    let t:=Real.pi/2
    let c:=Complex.mk (Real.cos θ) (Real.sin θ)
    let T:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    let Φ:=fun z:E=>c*P.originalPhi a b z
    let F:=actualRecoveryNativeOriginalComplexTensor s T (actualOrientedDual D.orientation H.g T)
    let K:=P.originalCorrected a b
    let w:=actualRecoveryNativeGaugeFromOldMetric P.metric (registeredAngleD U t)
    let G:=registeredAngleMetric P.metric U (fun _=>w) t
    let First:=registeredAngleFirst U Φ F K (fun _=>w) t
    let Ω:=actualRecoveryPrescribedNativeSpatialCurvature w U K
    ActualOriginalRotationChart P.dom P.metric Er Φ F K →
    (∀z∈P.dom,0<1+P.metric z 0 0) →
    ∀z∈P.dom,restActualGraphProjection z∈e.target →
      restMassActualNativeSpacetimeTensorPull s met z=G z ∧
      restMassActualNativeSpacetimeTensorPull s (fun x=>(Z x).1) z=readRealTwo First z ∧
      (restMassActualNativeSpacetimeTensorPull s (fun x=>(Z x).2) z=readImagTwo First z ∧
        restMassActualNativeSpacetimeTensorPull s (fun x=>(Z x).2) z=physicalPointDual (G z) (readRealTwo First z) 1) ∧
      restMassPhysicalSpatialBlock (restMassActualNativeSpacetimeTensorPull s (fun x=>(Crab x).1)) z=Ω z ∧
      (Ω z).transpose= -(Ω z) ∧
      (1+P.metric z 0 0)/(2*registeredAngleD U t z)=
        (1+H.g (s z) (α • H.T (s z)) (α • H.T (s z)))/
          (2*Complex.normSq (chiAngle ((1-knActualRawPhysicalMarkedErnst H D (s z))/2) t)) := by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro e α H' reg pt o a b W s met Z Crab ss ec ei P pq pr Er U t c T Φ F K w G First Ω rot safe z hz tz
  have proper:=kn_actual_the_Hodge_positive_center_mark_of_one_genuine_orbit_atlas_transports_the_same_orientation_to_every_point_of_every_registered_original_affine_room_with_that_chart_and_physical_clock H D σ C ori q P pq pr
  have rows:=kn_actual_every_supplied_genuine_ADM_actual_section_room_with_the_actual_read_map_itself_owns_the_full_horizontal_metric_and_stationary_time_column_on_its_native_chart H D σ e ss ec ei pt P pr safe z ⟨hz,tz⟩
  let g:=restMassActualNativeSpacetimeTensorPull s H.g
  have gy:P.metric z=g z:=rows.2.2 H.g
  have ro:(fun z:E=>(P.read z).val)=s:=funext pr
  let Kp:=actualRecoveryNativeOriginalComplexTensor s (knActualPhysicalCorrectedRealTwo H' o a b) (actualCorrectedTwistTwo H' o a b)
  have Ky:K z=Kp z:=by
    simpa only [ro] using kn_actual_every_true_Hodge_oriented_stationary_box_reads_one_actual_corrected_Killing_two_form_and_its_real_twist_on_the_very_same_original_four_tangent_columns P o proper a b z hz
  have fy:Φ z=c*knActualOriginalCoulombPotentialAt H D (s z):=by
    change c*Complex.mk (a (P.read z).val) (b (P.read z).val)=_
    rw [pr];rfl
  have unp:U z≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator P.dom P.metric Er Φ F K rot z hz (safe z hz)
  have good:1+g z 0 0≠0:=by rw [←gy];exact (safe z hz).ne'
  have f1:=kn_actual_the_entire_first_native_Maxwell_field_is_the_pull_of_one_global_genuine_spacetime_form_constructed_from_its_true_angular_phase_and_the_same_transformed_second_field_before_any_bracket_or_spin_vanishes H D σ e θ z ss ei tz good unp
  have gauge:w z=actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U t) z:=by
    unfold w actualRecoveryNativeGaugeFromOldMetric
    rw [gy]
  have f1' : actualRecoveryNativeOriginalComplexTensor s (fun x=>(Z x).1) (fun x=>(Z x).2) z=First z := by
    change actualRecoveryNativeOriginalComplexTensor s (fun x=>(Z x).1) (fun x=>(Z x).2) z=
      registeredAngleFirst U (fun u=>c*knActualOriginalCoulombPotentialAt H D (s u)) F Kp
        (fun _=>actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U t)) t z at f1
    simpa only [First,registeredAngleFirst,rankScaledField,rankUnscaledField,←gauge,←fy,←Ky] using f1
  have hd := (kn_actual_a_genuine_electrovac_room_gives_the_physical_spacetime_Hodge_and_all_alternating_rows_of_both_prescribed_horizontal_fields_before_commutator_rigidity_on_one_native_chart
    P.dom P.metric Er Φ F K rot z hz unp).2.2.2.1.1
  have fe : restMassActualNativeSpacetimeTensorPull s (fun x=>(Z x).1) z=readRealTwo First z :=
    congrArg complexReMatrix f1'
  have fi : restMassActualNativeSpacetimeTensorPull s (fun x=>(Z x).2) z=readImagTwo First z :=
    congrArg complexImMatrix f1'
  have fb : restMassActualNativeSpacetimeTensorPull s (fun x=>(Z x).2) z=physicalPointDual (G z) (readRealTwo First z) 1 := by
    rw [fi,←hd]
    ext i j
    rw [physicalPointDual_eq_coord,one_mul]
  have cv := (kn_actual_the_original_horizontal_projective_Maxwell_Gauss_book_gives_every_true_spatial_component_of_the_global_paired_electric_form_and_the_unintegrated_curvature_not_just_the_cyclic_Hodge_density_on_each_genuine_positive_source_room
    H D σo σ os no un lap θ e (σ q) ss ei P pr proper z hz tz).1
  have sk := actual_recovery_the_native_prescribed_spatial_curvature_is_skew P.dom P.metric Er Φ F K rot w z hz
  have mx : P.metric z 0 0=H.g (s z) (α • H.T (s z)) (α • H.T (s z)) := by
    rw [gy]
    change H.g (s z) (mfderiv NativeSpaceTimeModel STModel s z (eAxis 0))
      (mfderiv NativeSpaceTimeModel STModel s z (eAxis 0))=_
    rw [rows.1]
  refine ⟨rows.2.1,fe,⟨fi,fb⟩,?_,?_,?_⟩
  · ext i j
    exact cv i j
  · ext i j
    exact sk j i
  · rw [mx]
    rfl


theorem actual_Gauss_the_same_pre_rigidity_native_slot_reads_all_four_covariant_tensor_norms_with_its_own_real_normal_and_shape_correction
    (S₀ : ActualPairSlot) (K₀ : GMat) (Ef X db : V3) (b m : ℝ)
    (G F F₂ : Cov2) (C : E→GMat) (φ : E→ℂ) (y : E)
    (rows : KnActualAllPhysicalDiracRowsInTheSameTrueOriginalSource S₀ K₀ Ef X db b m G F F₂ C φ y)
    (skew : (C y).transpose= -(C y)) :
    let J:=knActualNativeHorizontalSpinTetrad G y
    let L:=actualRecoveryNativeSpatialFrameBlock J
    let h:=restMassPhysicalSpatialBlock G y
    let e:=actualGaussCovariantNormalOneForm (F y) (restMassTrueGraphNormal G y).ofLp
    let d:=actualGaussCovariantNormalOneForm (physicalPointDual (G y) (F y) 1) (restMassTrueGraphNormal G y).ofLp
    let K:=actualGaussCorrectedNativeTimeShape G C y
    L.transpose*h*L=1 ∧ S₀.K₂=matrixSq (L.transpose*K*L) ∧
      S₀.E₁=L.transpose.mulVec e ∧ S₀.B₁=L.transpose.mulVec d ∧
      S₀.c=horizontalCurvatureDensityRead 1 (L.transpose*C y*L) := by
  intro J L h e d K
  obtain ⟨_,met,space,ν,shape,ks,_,_,_,el,mag,_,c,_,_⟩:=rows
  have ax (i : Ix4) : J i 0=(restMassTrueGraphNormal G y) i := by
    have col : J.mulVec (frameUnit 0)=fun j=>J j 0 := by
      funext j
      simp [Matrix.mulVec,dotProduct,frameUnit,Pi.single_apply,mul_ite]
    exact congrFun (col.symm.trans ν) i
  have zeroTime (i:Ix3):J 0 i.succ=0:=space i
  have gram : L.transpose*h*L=1 := by
    ext i j
    have got := congrArg (fun V : FourMatrix=>V i.succ j.succ) met
    change ηLorentzFour i.succ j.succ=(J.transpose*G y*J) i.succ j.succ at got
    have η : ηLorentzFour i.succ j.succ=(1:GMat) i j := by
      rw [←normDFrame_is_etaLorentz]
      simp [normDFrame,normFrameSign,Matrix.diagonal_apply,Matrix.one_apply,Fin.succ_ne_zero,Fin.succ_inj]
    rw [η] at got
    simpa only [L,actualRecoveryNativeSpatialFrameBlock,h,restMassPhysicalSpatialBlock,Matrix.of_apply,
      Matrix.mul_apply,Matrix.transpose_apply,Matrix.submatrix_apply,
      Fin.sum_univ_succ,Fin.sum_univ_zero,zeroTime,mul_zero,zero_mul,add_zero,zero_add] using got.symm
  have KG : L.transpose*K*L=K₀ := by
    have eq := actual_Gauss_corrected_shape_equals_its_covariant_slice_correction_in_the_original_measured_frame_even_before_zero_cost
      h L (actualGaussOrdinaryNativeTimeShape G y) (C y) (actualRecoveryTrueProductShift G y).ofLp
      (restMassTrueGraphLapse G y) gram skew
    exact eq.trans shape.symm
  refine ⟨gram,ks.symm.trans (congrArg matrixSq KG.symm),?_,?_,c⟩
  · exact el.trans (actual_Gauss_the_same_normal_contraction_is_the_intrinsic_covector_on_the_original_section
      (F y) J (restMassTrueGraphNormal G y).ofLp ax space)
  · exact mag.trans (actual_Gauss_the_same_normal_contraction_is_the_intrinsic_covector_on_the_original_section
      (physicalPointDual (G y) (F y) 1) J (restMassTrueGraphNormal G y).ofLp ax space)


theorem actual_Gauss_the_true_original_Ernst_room_pays_its_full_smooth_pre_rigidity_metric_first_Hodge_pair_curvature_and_mass
    (O : Set E) (g : Cov2) (Er Φ : E→ℂ) (F K : E→Two)
    (P : ActualOriginalRotationChart O g Er Φ F K) (safe : ∀x∈O,0<1+g x 0 0) :
    let U:=originalU Er
    let t:=Real.pi/2
    let w:=actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U t)
    let G:=registeredAngleMetric g U (fun _=>w) t
    let A:=registeredAngleFirst U Φ F K (fun _=>w) t
    let C:=actualRecoveryPrescribedNativeSpatialCurvature w U K
    (∀ i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O) ∧ (∀z∈O,(G z).det<0) ∧
    (∀ i j,ContDiffOn ℝ ∞ (fun z=>readRealTwo A z i j) O) ∧
    (∀ i j,ContDiffOn ℝ ∞ (fun z=>readImagTwo A z i j) O) ∧
    (∀ i j,ContDiffOn ℝ ∞ (fun z=>C z i j) O) ∧
    ContDiffOn ℝ ∞ (fun z=>(1+g z 0 0)/(2*registeredAngleD U t z)) O := by
  intro U t w G A C
  have body := actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart
    O g Er Φ F K P safe
  have curves := (kn_actual_a_genuine_native_Ernst_room_with_its_original_positive_time_gap_pays_all_smooth_spatial_curvature_paired_electric_and_physical_stationary_covector_rows_including_ergoregion_points_before_any_spin_vanishes
    O g Er Φ F K P safe).1
  let χ:=fun z=>chiAngle (U z) t
  let δ:=registeredAngleD U t
  have uS := actual_originalU_smooth_on O Er P.ernst.ernstSmooth
  have χid : χ=U := funext (fun z=>kn_sZero_actual_angle_uses_U (U z))
  have χS : ContDiffOn ℝ ∞ χ O:=χid.symm ▸ uS
  have nz (z : E) (hz : z∈O) : χ z≠0 := by
    rw [χid]
    exact actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator O g Er Φ F K P z hz (safe z hz)
  have nc (z : E) (hz : z∈O) : δ z≠0 := (Complex.normSq_pos.mpr (nz z hz)).ne'
  have dS : ContDiffOn ℝ ∞ δ O := by
    change ContDiffOn ℝ ∞ (fun z=>Complex.normSq (χ z)) O
    simp only [Complex.normSq_apply]
    have r:=Complex.reCLM.contDiff.comp_contDiffOn χS
    have i:=Complex.imCLM.contDiff.comp_contDiffOn χS
    exact (r.mul r).add (i.mul i)
  have ws (j : Ix4) : ContDiffOn ℝ ∞ (fun z=>w z j) O :=
    actual_recovery_the_prescribed_native_gauge_is_smooth_from_the_original_cartesian_slots g δ O dS (P.gSmooth 0)
      (fun z hz=>(safe z hz).ne') j
  let J:=fun z=>actualRankA stationTime (w z) (δ z)
  have js (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>J z i j) O := by
    change ContDiffOn ℝ ∞ (fun z=>(1:FourMatrix) i j+rankTerm stationTime (fun k=>w z k/δ z) i j) O
    simp_rw [rankTerm_slot]
    exact contDiffOn_const.add (contDiffOn_const.mul ((ws j).div dS nc))
  have inv : ContDiffOn ℝ ∞ (fun z=>((2:ℂ)*χ z)⁻¹) O := by
    have Z : ContDiffOn ℝ ∞ (fun z=>(2:ℂ)*χ z) O := contDiffOn_const.mul χS
    intro z hz
    exact (actual_real_smooth_complex_inverse _ z ∞ (Z.contDiffAt (P.ernst.isOpen.mem_nhds hz))
      (mul_ne_zero (by norm_num) (nz z hz))).contDiffWithinAt
  have raw (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>writtenAngleZFirst (U z) (Φ z) (F z) (K z) t i j) O := by
    change ContDiffOn ℝ ∞ (fun z=>F z i j-Φ z*((cosAngle t-1)*K z i j/(2*χ z))) O
    simp_rw [div_eq_mul_inv]
    exact (P.FSmooth i j).sub (P.phiSmooth.mul ((contDiffOn_const.mul (P.ernst.Hsmooth i j)).mul inv))
  have full (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>A z i j) O := by
    change ContDiffOn ℝ ∞ (fun z=>star (χ z)*(∑ k:Ix4,∑ l:Ix4,
      (J z k i:ℂ)*(J z l j:ℂ)*writtenAngleZFirst (U z) (Φ z) (F z) (K z) t k l)) O
    have cw:=Complex.conjCLE.contDiff.comp_contDiffOn χS
    have entry(k l : Ix4):ContDiffOn ℝ ∞ (fun z=>(J z k i:ℂ)*(J z l j:ℂ)*
        writtenAngleZFirst (U z) (Φ z) (F z) (K z) t k l) O :=
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn (js k i)).mul
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (js l j))).mul (raw k l)
    exact cw.mul (ContDiffOn.sum (fun k _=>ContDiffOn.sum (fun l _=>entry k l)))
  refine ⟨body.1,body.2.1,fun i j=>Complex.reCLM.contDiff.comp_contDiffOn (full i j),
    fun i j=>Complex.imCLM.contDiff.comp_contDiffOn (full i j),curves,?_⟩
  exact (contDiffOn_const.add (P.gSmooth 0 0)).div (contDiffOn_const.mul dS)
    (fun z hz=>mul_ne_zero (by norm_num) (nc z hz))

#print axioms actual_Gauss_the_true_original_Ernst_room_pays_its_full_smooth_pre_rigidity_metric_first_Hodge_pair_curvature_and_mass

#print axioms actual_Gauss_the_same_pre_rigidity_native_slot_reads_all_four_covariant_tensor_norms_with_its_own_real_normal_and_shape_correction

#print axioms actual_Gauss_every_registered_original_room_of_the_same_G_before_any_zero_cost_has_the_literal_physical_metric_both_first_Maxwell_forms_and_the_same_curvature_and_mass
end
end EMClassification.Tod3.Recovery

