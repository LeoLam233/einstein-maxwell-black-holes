import TOD2_FORWARD_KN_ACTUAL_THE_NATIVE_GAUSS_BOOK_ON_ONE_GENUINE_GLOBAL_SECTION_SUFFICES_FOR_THE_ROUND_CARTAN_ZERO_ON_EVERY_ORIGINAL_KILLING_TIME_WITHOUT_REMEASURING_ANY_SPINOR_M80
import TOD2_FORWARD_KN_ACTUAL_THE_TWIST_FREE_SECOND_PROJECTIVE_POTENTIAL_OF_THE_ONE_ORIGINAL_HORIZONTAL_SECTION_IS_A_SINGLE_ORBIT_FUNCTION_READ_IN_EV_H0E44174539_M114
import TOD2_FORWARD_KN_ACTUAL_AN_ORIGINAL_AFFINE_ROOM_HAS_SURJECTIVE_PHYSICAL_DERIVATIVE_ON_EVERY_POINT_AND_ITS_FOUR_BY_FOUR_ZERO_MAXWELL_VALUES_ARE_THE_TRUE_ZERO_FIELD_ON_ALL_TANGENTS_M92
import TOD2_FORWARD_KN_ACTUAL_THE_SELECTED_PHYSICAL_DIRAC_BOOK_CAN_RETAIN_ITS_TRUE_NORMAL_TETRAD_BOTH_MARKED_MAXWELL_FIELDS_SHIFT_CURVATURE_AND_IMAGINARY_POTENTIAL_IN_ITS_OWN_ORIGINAL_ROOM_RAW_M116

/-! In the original adapted product the genuine Ernst scalar has no time column.  Its
physical spacetime gradient and its signed length are therefore determined by the
*same sectional first jet*, even before any spin equality.  The DOC radial barrier
can use these data without postulating four-dimensional vanishing of Gauss slots
in neighborhoods away from the actual maximal section. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9500000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The original projective density, actual graph lapse, angular energy and
axial component, all read from a single real adapted section chart. -/
def knActualFourSectionalReadsForThePhysicalSignedRadialDual
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (q:OrbitSpace H.flow H.outside):ℝ×ℝ×ℝ×ℝ:=
  let e:=C.chart q
  let x:=e q
  let y:=restTimeWrittenSlice 0 x
  let j:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e D.a⁻¹ z).val
  let g:=restMassActualNativeSpacetimeTensorPull j H.g
  let U:=originalU (knActualRawPhysicalMarkedErnst H D∘j)
  let δ:=registeredAngleD U (Real.pi/2)
  let G:=registeredAngleMetric g U (fun _=>actualRecoveryNativeGaugeFromOldMetric g δ) (Real.pi/2)
  let h:=C.metric q x
  let n:=restMassTrueGraphLapse G y
  let X:=(actualRecoveryTrueProductShift G y).ofLp
  let f:=knActualPhysicalOriginalRadialPotential H D ∘ e.symm
  let a:=fun i:Ix3=>(fderiv ℝ f x (endUnitAxis i))/n
  (δ y,n,∑i:Ix3,∑j:Ix3,h⁻¹ i j*(a i*a j),∑i:Ix3,a i*X i)

private theorem raise_by_the_genuine_onto_four_derivative
    (g:MetricField M) (P:M→ℝ) (j:E→M) (y:E) (dP:MDifferentiableAt STModel RModel P (j y))
    (dj:MDifferentiableAt NativeSpaceTimeModel STModel j y) (onto:Surjective (mfderiv NativeSpaceTimeModel STModel j y))
    (A:Cov2) (ug:IsUnit (A y).det) (sy:(A y).transpose=A y)
    (gram:A y=restMassActualNativeSpacetimeTensorPull j g y):
    ∃v:TVec (j y),(∀w,mfderiv STModel RModel P (j y) w=g (j y) v w) ∧
      g (j y) v v=frameTwoEval (A y)⁻¹ (chartPartial (P∘j) y) (chartPartial (P∘j) y):=by
  let J:E→L[ℝ]TVec (j y):=mfderiv NativeSpaceTimeModel STModel j y
  let L:TVec (j y)→L[ℝ]ℝ:=mfderiv STModel RModel P (j y)
  let Q:=P∘j
  let a:=chartPartial Q y
  let u:E:=WithLp.toLp 2 ((A y)⁻¹ *ᵥ a)
  have chain:fderiv ℝ Q y=L.comp J:=by
    change fderiv ℝ (P∘j) y=_
    exact (show mfderiv NativeSpaceTimeModel RModel (P∘j) y=fderiv ℝ (P∘j) y from mfderiv_eq_fderiv).symm.trans (mfderiv_comp y dP dj)
  have read(v:E):L (J v)=a ⬝ᵥ v.ofLp:=by
    have d:fderiv ℝ Q y v=L (J v):=congrArg (fun f:E→L[ℝ]ℝ=>f v) chain
    apply d.symm.trans
    conv_lhs => rw [←sum_smul_eAxis v]
    change fderiv ℝ Q y (∑i:Ix4,v i • eAxis i)=∑i:Ix4,a i*v i
    simp only [map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)
  have physical(v w:E):g (j y) (J v) (J w)=frameTwoEval (A y) v.ofLp w.ofLp:=by
    have a₀:=actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings g j y v w
    change chartB (restMassActualNativeSpacetimeTensorPull j g) y v w=g (j y) (J v) (J w) at a₀
    have same:chartB (restMassActualNativeSpacetimeTensorPull j g) y v w=chartB A y v w:=by
      rw [chartB_eval,chartB_eval,gram]
    exact a₀.symm.trans (same.trans (kn_actual_original_frame_matrix_on_real_coordinate_vectors_equals_the_continuous_tensor_on_the_same_vectors A y v.ofLp w.ofLp).symm)
  have raise(v:E):frameTwoEval (A y) u.ofLp v.ofLp=a ⬝ᵥ v.ofLp:=by
    change ((A y)⁻¹ *ᵥ a) ⬝ᵥ (A y *ᵥ v.ofLp)=_
    rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,sy,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ ug,Matrix.one_mulVec]
  refine ⟨J u,?_,?_⟩
  · intro w
    obtain ⟨v,rfl⟩:=onto w
    exact (read v).trans ((raise v).symm.trans (physical u v).symm)
  · rw [physical,raise]
    rfl

theorem kn_actual_the_one_original_spatial_jet_and_the_true_metric_of_its_registered_Dirac_section_give_the_signed_four_dimensional_Ernst_gradient_without_measuring_a_Dirac_equality_anywhere_off_the_section
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ:ℝ) (q:OrbitSpace H.flow H.outside)
    (S₀:ActualPairSlot) (K₀:M3) (Ef X db:V3) (b:ℝ)
    (marked:KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q S₀ K₀ Ef X db b)
    (pp:∀z,0<knActualPhysicalOriginalRadialPotential H D z)
    (pos:∀l:Tangent,l≠0→0<spinPhysicalQuadratic (C.metric q (C.chart q q)) l):
    let A:=knActualFourSectionalReadsForThePhysicalSignedRadialDual H D σ C q
    let P:=fun z:M=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D z)).re
    0<A.1 ∧ 0<A.2.1 ∧ ∃w:TVec (σ q).val,(∀v,mfderiv STModel RModel P (σ q).val v=H.g (σ q).val w v) ∧
      H.g (σ q).val w w=A.1*(A.2.1^2*A.2.2.1-A.2.2.2^2):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro A P
  let e:=C.chart q
  let x:=e q
  let y:=restTimeWrittenSlice 0 x
  let π:=restActualGraphProjection
  let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
  let j₀:=restMassActualProductChartRead W e D.a⁻¹
  let j:=fun z:E=>(j₀ z).val
  let p:=knActualPhysicalOriginalRadialPotential H D
  let f:=p∘e.symm
  let g:=restMassActualNativeSpacetimeTensorPull j H.g
  let Er:=knActualRawPhysicalMarkedErnst H D ∘ j
  let U:=originalU Er
  let δ:=registeredAngleD U (Real.pi/2)
  let G:=registeredAngleMetric g U (fun _=>actualRecoveryNativeGaugeFromOldMetric g δ) (Real.pi/2)
  let n:=restMassTrueGraphLapse G y
  let a:=fun i:Ix3=>fderiv ℝ f x (endUnitAxis i)/n
  let z:=j y
  obtain ⟨B,_,reg,hy,rot,safe,hC,_⟩:=marked
  have jr:(fun z:E=>(B.read z).val)=j:=funext reg
  have gm(t:E) (ht:t∈B.dom):B.metric t=g t:=by
    change B.pullOriginal H.g t=restMassActualNativeSpacetimeTensorPull j H.g t
    rw [←jr];exact kn_actual_a_true_affine_stationary_chart_reads_an_arbitrary_physical_tensor_on_its_own_four_manifold_derivative_columns B H.g t ht
  let GB:=registeredAngleMetric B.metric U (fun _=>actualRecoveryNativeGaugeFromOldMetric B.metric δ) (Real.pi/2)
  have gB:GB y=G y:=by
    change actualRankMetric (B.metric y) stationTime (actualRecoveryNativeGaugeFromOldMetric B.metric δ y) (δ y)=
      actualRankMetric (g y) stationTime (actualRecoveryNativeGaugeFromOldMetric g δ y) (δ y)
    unfold actualRecoveryNativeGaugeFromOldMetric
    rw [gm y hy]
  have hb:restMassPhysicalSpatialBlock GB y=C.metric q x:=hC.symm
  have Bpos:∀l:Tangent,l≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock GB y) l:=by rwa [hb]
  obtain ⟨con,lor,sy,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart B.dom B.metric _ _ _ _ rot safe y hy Bpos
  have hd:0<(restMassPhysicalSpatialBlock GB y).det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame GB y con lor sy Bpos).1
  have npB:0<restMassTrueGraphLapse GB y:=(rest_mass_true_graph_normal_really_future_and_unit GB y con lor hd).1
  have nreg:restMassTrueGraphLapse GB y=n:=
    congrArg (fun m:FourMatrix=>(Real.sqrt (-(m⁻¹ 0 0)))⁻¹) gB
  have np:0<n:=nreg ▸ npB
  have rX:(actualRecoveryTrueProductShift GB y).ofLp=(actualRecoveryTrueProductShift G y).ofLp:=by
    unfold actualRecoveryTrueProductShift restMassTrueGraphNormal restMassTrueGraphLapse
    rw [gB]
  have Qr:P∘j=f∘π:=by
    funext v
    have zq:= (actual_recovery_the_original_normalized_clock_and_native_orbit_are_the_exact_section_chart H D σ C q (j₀ v)).1
    have orb:H.actualOrbitProjection (j₀ v)=e.symm (π v):=by
      rw [←zq]
      change (W.symm (W (D.a⁻¹*v 0,e.symm (π v)))).2=_
      rw [W.symm_apply_apply]
    change P (j₀ v).val=p (e.symm (π v))
    exact (kn_actual_the_same_real_second_potential_is_read_on_every_representative_of_the_original_orbit_without_any_boundedness_or_smoothness_of_the_section_clock H D (j₀ v)).symm.trans (congrArg p orb)
  have center:z=(σ q).val:=by
    have v:=(kn_actual_the_registered_second_potential_used_by_the_Dirac_book_is_the_same_original_scalar_in_every_actual_section_chart_with_its_whole_first_germ H D σ sec e).1 x
    exact v.trans (congrArg (fun b=>(σ b).val) (e.left_inv (C.memSource q)))
  have smj:MDifferentiableAt NativeSpaceTimeModel STModel j y:=by
    rw [←jr]
    let H':=knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
    have sm:ContMDiffOn NativeSpaceTimeModel STModel ∞ (fun v:E=>(B.read v).val) B.dom:=
      (contMDiff_subtype_val (I:=STModel) (U:=H'.actualOutsideOpen)).comp_contMDiffOn B.smooth
    exact (sm.contMDiffAt (B.dom_open.mem_nhds hy)).mdifferentiableAt (by simp)
  have onto:Surjective (mfderiv NativeSpaceTimeModel STModel j y):=by
    rw [←jr];exact kn_actual_every_original_spacetime_affine_read_has_surjective_true_manifold_derivative_at_every_point_of_its_actual_room B y hy
  have smP:MDifferentiableAt STModel RModel P z:=((kn_actual_the_true_ADM_radial_Ernst_potential_is_smooth_on_the_real_DOC_from_its_own_positive_orbit_values_without_any_spacetime_regularity_input H D pp).contMDiffAt (H.actualOutside_isOpen.mem_nhds (j₀ y).property)).mdifferentiableAt (by simp)
  have smQ:DifferentiableAt ℝ (P∘j) y:=mdifferentiableAt_iff_differentiableAt.mp (smP.comp y smj)
  have back:f=(P∘j)∘restTimeWrittenSlice 0:=by
    rw [Qr];funext v;change f v=f (restActualGraphProjection (restTimeWrittenSlice 0 v));rw [rest_actual_graph_projection_slice]
  have df:DifferentiableAt ℝ f x:=by
    rw [back]
    exact smQ.comp x (rest_time_written_slice_hasFDerivAt 0 x).differentiableAt
  have d4:fderiv ℝ (P∘j) y=(fderiv ℝ f x).comp π:=by
    have rad:π y=x:=rest_actual_graph_projection_slice 0 x
    have md:DifferentiableAt ℝ f (π y):=rad.symm ▸ df
    rw [Qr,fderiv_comp y md π.differentiableAt,π.fderiv,rad]
  have rows:chartPartial (P∘j) y=knActualBasicRadialCovector (restMassTrueGraphLapse GB y • a):=by
    funext i
    refine Fin.cases ?_ (fun i=>?_) i
    · change fderiv ℝ (P∘j) y (eAxis 0)=0
      rw [d4,ContinuousLinearMap.comp_apply,rest_actual_graph_projection_axis0,map_zero]
    · change fderiv ℝ (P∘j) y (eAxis i.succ)=restMassTrueGraphLapse GB y*(fderiv ℝ f x (endUnitAxis i)/n)
      rw [d4,ContinuousLinearMap.comp_apply,rest_actual_graph_projection_axes,nreg]
      field_simp [np.ne']
  have sq:=kn_actual_the_same_genuine_old_metric_raises_each_measured_basic_radial_cotangent_to_D_times_its_ADM_energy_minus_its_axial_square_before_picking_any_horizon B.dom B.metric _ _ _ _ rot safe y hy a Bpos
  obtain ⟨v,ev,val⟩:=raise_by_the_genuine_onto_four_derivative H.g P j y smP smj onto B.metric (isUnit_iff_ne_zero.mpr (rot.gNeg y hy).ne) (rot.gSymm y) (gm y hy)
  have value:H.g z v v=δ y*(n^2*(∑i:Ix3,∑l:Ix3,(C.metric q x)⁻¹ i l*(a i*a l))-(∑i:Ix3,a i*(actualRecoveryTrueProductShift G y).ofLp i)^2):=by
    exact val.trans ((congrArg (fun a:RealFrameSlots=>frameTwoEval (B.metric y)⁻¹ a a) rows).trans (sq.2.trans (by rw [nreg,hb,rX])))
  refine ⟨sq.1,np,?_⟩
  change ∃ v:TVec (σ q).val,(∀w,mfderiv STModel RModel P (σ q).val w=H.g (σ q).val v w) ∧ H.g (σ q).val v v=_
  exact (congrArg (fun b:M=>∃v:TVec b,(∀w,mfderiv STModel RModel P b w=H.g b v w) ∧ H.g b v v=A.1*(A.2.1^2*A.2.2.1-A.2.2.2^2)) center).mp ⟨v,ev,value⟩

theorem kn_actual_the_original_two_way_DOC_excludes_a_nonzero_Cartan_drift_from_the_same_registered_sectional_Dirac_fields_and_the_round_spatial_energy_without_a_spacetime_tetrad_at_each_time
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ) (mp:0<D.sameADMMass)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ:ℝ)
    (slots:OrbitSpace H.flow H.outside→ActualPairSlot) (K:OrbitSpace H.flow H.outside→M3)
    (E₀ X db:OrbitSpace H.flow H.outside→V3) (b:OrbitSpace H.flow H.outside→ℝ)
    (registered:∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (slots q) (K q) (E₀ q) (X q) (db q) (b q))
    (sp:∀q,∀l:Tangent,l≠0→0<spinPhysicalQuadratic (C.metric q (C.chart q q)) l)
    (Y:OrbitSpace H.flow H.outside→SpaceModel) (c:SpaceModel) (d k:ℝ) (hd:0≤d)
    (e:(OrbitSpace H.flow H.outside)≃ₜactualRecoveryRadialExterior c (D.sameADMMass*d)) (read:∀q,(e q).val=Y q):
    let p:=knActualPhysicalOriginalRadialPotential H D
    let A:=knActualFourSectionalReadsForThePhysicalSignedRadialDual H D σ C
    let N:=fun q=>(A q).2.1
    (∀q,0<p q) → (∀q,p q^2-N q^2=d^2) → (∀q,dist (Y q) c=D.sameADMMass*(p q+N q)) →
    (∀q,(A q).2.2.1=D.sameADMMass⁻¹^2 ∧ (A q).2.2.2=k) → k=0:=by
  intro p A N pp gap rad round
  let P:=fun z:M=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D z)).re
  have atSection(q:OrbitSpace H.flow H.outside):=
    kn_actual_the_one_original_spatial_jet_and_the_true_metric_of_its_registered_Dirac_section_give_the_signed_four_dimensional_Ernst_gradient_without_measuring_a_Dirac_equality_anywhere_off_the_section H D σ sec C θ q (slots q) (K q) (E₀ q) (X q) (db q) (b q) (registered q) pp (sp q)
  have np(q:OrbitSpace H.flow H.outside):0<N q:=(atSection q).2.1
  have smooth:ContMDiffOn STModel RModel ∞ P H.outside:=
    kn_actual_the_true_ADM_radial_Ernst_potential_is_smooth_on_the_real_DOC_from_its_own_positive_orbit_values_without_any_spacetime_regularity_input H D pp
  have deriv(z:M) (hz:z∈H.outside):MDifferentiableAt STModel RModel P z:=(smooth.contMDiffAt (H.actualOutside_isOpen.mem_nhds hz)).mdifferentiableAt (by simp)
  have cont:=kn_actual_the_single_original_time_orientation_applied_to_the_differential_of_a_C_one_scalar_is_continuous_on_its_entire_original_open_domain H H.outside H.actualOutside_isOpen P (smooth.of_le (by simp))
  apply kn_actual_the_original_DOC_forces_its_native_round_Cartan_constant_to_vanish_before_identifying_the_Kerr_Newman_model_without_any_horizon_axis_or_angular_zero H D mp Y c d k hd e read N np pp gap rad deriv cont
  apply kn_actual_the_single_true_stationary_section_controls_the_genuine_radial_gradient_and_its_signed_length_on_the_entire_original_DOC H D σ sec (fun q=>(N q/D.sameADMMass)^2-k^2) deriv
  intro q
  obtain ⟨density,_,v,ev,val⟩:=atSection q
  refine ⟨v,ev,(A q).1,density,?_⟩
  change H.g (σ q).val v v=(A q).1*(N q^2*(A q).2.2.1-(A q).2.2.2^2) at val
  rw [(round q).1,(round q).2] at val
  simpa only [div_eq_mul_inv,mul_pow] using val

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_one_original_spatial_jet_and_the_true_metric_of_its_registered_Dirac_section_give_the_signed_four_dimensional_Ernst_gradient_without_measuring_a_Dirac_equality_anywhere_off_the_section
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_two_way_DOC_excludes_a_nonzero_Cartan_drift_from_the_same_registered_sectional_Dirac_fields_and_the_round_spatial_energy_without_a_spacetime_tetrad_at_each_time
