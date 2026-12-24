import _native_ldh_flux_15.C30RSeatFluxMarkedRoom
import TOD2_C30R_ACTUAL_IN_THE_GENUINE_ORIGINAL_HARMONIC_ORBIT_CHART_THE_STATIONARY_QUOTIENT_OF_ANY_SMOOTH_PHYSICAL_CUT_AND_ITS_OWN_ACTUAL_TANGENTS_EQUALS_THE_MARKED_ADM_METRIC_WITHOUT_A_SLOPE_INPUT_M316
import integration_tod3.RecoveryActualTrueProductSameADMMetric

/-! The actual Gauss slot in its selected physical source chart already
contains the original shift of the same final horizontal section. Read its
covector, squared norm, and spatial Gram in that chart, keeping the actual
ambient Killing vector and the original normalized lapse. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Filter Matrix Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux Recovery ChartCovariance StationaryRicci StationaryRotation StationaryTransform
open EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem the_actual_chosen_Gauss_shift_is_the_original_metric_Killing_covector_and_has_the_same_true_normal_lapse_identity_in_its_own_source_room
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ:ℝ) (q:OrbitSpace H.flow H.outside)
    (S₀:ActualPairSlot) (K₀:M3) (Ef X db:V3) (β₀:ℝ) (η:(x:M)→TVec x)
    (book:ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C θ q S₀ K₀ Ef X db β₀) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let e:=C.chart q
    let κ:=fun z=>(σ z).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let n:=fun z=> -met (κ z) (η (κ z)) (D.a⁻¹ • H.T (κ z))
    let p:=κ q
    let T:=D.a⁻¹ • H.T p
    let k:=κ∘e.symm
    let J:=mfderiv NativeSpaceModel STModel k (e q)
    let h:=C.metric q (e q)
    let b:=fun i:Ix3=>met p T (J (endUnitAxis i))
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    (∀z,met (κ z) (η (κ z)) (η (κ z))= -1) →
    (∀z,∀u:TangentSpace CutModel z,met (κ z) (η (κ z)) (mfderiv CutModel STModel κ z u)=0) →
    (∀z,0<n z) → S₀.n=n q →
    (∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v) →
    0<1+H.g p T T ∧ (1-knActualRawPhysicalMarkedErnst H D p)/2≠0 ∧
    (∀i j,h i j=met p (J (endUnitAxis i)) (J (endUnitAxis j))) ∧
    ∃x:V3,h *ᵥ x=b ∧ dot3 x (h *ᵥ x)=S₀.n^2+met p T T ∧ X=actualSpinCoframe h *ᵥ x := by
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro e κ met n p T k J h b ss ec ei unit orth positive nslot pos
  obtain ⟨D₀,_,read,inside,rot,safe,metric,slots,_,_,_,_⟩:=book
  let α:=D.a⁻¹
  let s:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e α z).val
  let Er:=knActualRawPhysicalMarkedErnst H D∘s
  let U:=originalU Er
  let F₀:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
  let Φ:=fun z:E=>Complex.mk (Real.cos θ) (Real.sin θ)*D₀.originalPhi (fun v=>α*D.electric v) (fun v=>α*D.magnetic v) z
  let F:=actualRecoveryNativeOriginalComplexTensor s F₀ (actualOrientedDual D.orientation H.g F₀)
  let K:=D₀.originalCorrected (fun v=>α*D.electric v) (fun v=>α*D.magnetic v)
  let t:=Real.pi/2
  let w:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric D₀.metric (registeredAngleD U t)
  let G:=registeredAngleMetric D₀.metric U w t
  let z:=restTimeWrittenSlice 0 (e q)
  let x₀:=actualRecoveryTrueProductShift G z
  have hh:h=restMassPhysicalSpatialBlock G z:=metric
  have hp:∀v:Tangent,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G z) v:=by rwa [←hh]
  have qt:e q∈e.target:=e.map_source (C.memSource q)
  have zt:restActualGraphProjection z∈e.target:=(rest_actual_graph_projection_slice 0 (e q)).symm ▸ qt
  have di:z∈D₀.dom:=inside
  have dt:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart D₀.dom D₀.metric Er Φ F K rot safe
  have conn:MetricConnectionAt G z:=dt.2.2 z di
  have det:(G z).det<0:=dt.2.1 z di
  have sy:(G z).transpose=G z:=actual_registered_metric_symmetry D₀.metric U w rot.gSymm t z
  have lapse:= (kn_actual_one_given_raw_positive_Ernst_room_on_the_real_section_reads_its_actual_normal_Killing_lapse_and_mean_curvature_in_the_same_marked_chart
    H D σ sec η e ss ec ei unit orth positive _ D₀ read Φ F K rot safe (e q) qt di hp).1
  have nr:restMassTrueGraphLapse G z=S₀.n:=by
    change restMassTrueGraphLapse G z=n (e.symm (e q)) at lapse
    rw [e.left_inv (C.memSource q)] at lapse
    exact lapse.trans nslot.symm
  obtain ⟨clk,metricRead,originalRead⟩:=kn_actual_every_supplied_genuine_ADM_actual_section_room_with_the_actual_read_map_itself_owns_the_full_horizontal_metric_and_stationary_time_column_on_its_native_chart
    H D σ e ss ec ei _ D₀ read safe z ⟨di,zt⟩
  have sd:MDifferentiableAt NativeSpaceTimeModel STModel s z:=
    (kn_actual_every_actual_sheared_Killing_section_chart_on_its_whole_target_reads_its_true_physical_clock_and_all_four_jets_without_a_preferred_chart_label
      H D σ e z ss ei zt).1.mdifferentiableAt (by simp)
  obtain ⟨event,columns⟩:=kn_actual_on_the_original_zero_section_all_three_spatial_product_columns_are_the_derivatives_of_the_same_given_section_itself
    H D σ sec e (e q) sd
  have event':s z=p:=by simpa only [p,k,Function.comp_apply,e.left_inv (C.memSource q)] using event
  let L:=mfderiv NativeSpaceTimeModel STModel s z
  have qOriginal:0<1+H.g p T T:=by
    have old:=congrArg (fun B:FourMatrix=>B 0 0) (originalRead H.g)
    change D₀.metric z 0 0=H.g (s z) (L (eAxis 0)) (L (eAxis 0)) at old
    rw [show L (eAxis 0)=α • H.T (s z) from clk,event'] at old
    rw [←old]
    exact safe z di
  have UOriginal:(1-knActualRawPhysicalMarkedErnst H D p)/2≠0:=by
    have non:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator D₀.dom D₀.metric Er Φ F K rot z di (safe z di)
    change (1-knActualRawPhysicalMarkedErnst H D (s z))/2≠0 at non
    rwa [event'] at non
  have readB (u v:E):chartB G z u v=met (s z) (L u) (L v):=by
    calc
      _=chartB (restMassActualNativeSpacetimeTensorPull s met) z u v:=by rw [chartB_eval,chartB_eval,metricRead]
      _=_:=actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings met s z u v
  have gc (i j:Ix3):h i j=met p (J (endUnitAxis i)) (J (endUnitAxis j)):=by
    have row:=readB (eAxis i.succ) (eAxis j.succ)
    rw [chartB_axes,show L (eAxis i.succ)=J (endUnitAxis i) from columns i,
      show L (eAxis j.succ)=J (endUnitAxis j) from columns j,event'] at row
    exact (congrArg (fun A:SpinRealMatrix=>A i j) hh).trans row
  have axis (i:Ix3):restSpatialToSpaceTime (endUnitAxis i)=eAxis i.succ:=by
    apply PiLp.ext
    intro j
    fin_cases i <;> fin_cases j <;> rfl
  have dual (i:Ix3):chartB G z (eAxis 0) (restSpatialToSpaceTime (endUnitAxis i))=b i:=by
    rw [axis i,readB,show L (eAxis 0)=α • H.T (s z) from clk,
      show L (eAxis i.succ)=J (endUnitAxis i) from columns i,event']
  have hsym (i j:Ix3):h i j=h j i:=by
    rw [hh]
    exact congrArg (fun A:FourMatrix=>A j.succ i.succ) sy
  have bp (i:Ix3):endMatrixPair h x₀ (endUnitAxis i)=(h *ᵥ x₀.ofLp) i:=by
    fin_cases i <;> simp [endMatrixPair,Matrix.mulVec,dotProduct,endUnitAxis,Fin.sum_univ_three,hsym] <;> ring
  have affine:h *ᵥ x₀.ofLp=b:=by
    funext i
    have row:=actual_recovery_same_registered_metric_shift_dual G z conn det sy hp (endUnitAxis i)
    rw [←hh,bp i,dual i] at row
    exact row.symm
  have zz:actualRecoveryTrueSpatialPart (eAxis 0)=0:=by
    apply PiLp.ext
    intro i
    change (if i.succ=0 then (1:ℝ) else 0)=0
    rw [ite_eq_right (Fin.succ_ne_zero i)]
  have pair: endMatrixPair h x₀ x₀=dot3 x₀.ofLp (h *ᵥ x₀.ofLp):=by
    simp [endMatrixPair,dot3,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring
  have clkSquare:chartB G z (eAxis 0) (eAxis 0)=met p T T:=by
    rw [readB,show L (eAxis 0)=α • H.T (s z) from clk,event']
  have sq:=actual_recovery_forward_true_product_same_registered_metric_all_vectors G z conn det sy hp (eAxis 0) (eAxis 0)
  change chartB G z (eAxis 0) (eAxis 0)= -(restMassTrueGraphLapse G z)^2*(eAxis 0) 0*(eAxis 0) 0+
    endMatrixPair (restMassPhysicalSpatialBlock G z)
      (actualRecoveryTrueSpatialPart (eAxis 0)+(eAxis 0) 0 • x₀)
      (actualRecoveryTrueSpatialPart (eAxis 0)+(eAxis 0) 0 • x₀) at sq
  simp only [clkSquare,nr,show (eAxis (0:Ix4)) 0=1 from rfl,zz,one_smul,zero_add,←hh,pair] at sq
  have norm:dot3 x₀.ofLp (h *ᵥ x₀.ofLp)=S₀.n^2+met p T T:=by linarith only [sq]
  obtain ⟨_,_,_,_,_,_,_,readX,_,_,_,_,_,_,_⟩:=slots
  have Lblock:actualRecoveryNativeSpatialFrameBlock (knActualNativeHorizontalSpinTetrad G z)=actualSpinFrame (restMassPhysicalSpatialBlock G z):=
    (kn_actual_the_preferred_triangular_spin_frame_of_the_true_horizontal_metric_is_the_whole_spatial_part_of_an_explicit_original_oriented_normal_tetrad_without_any_further_normalization_or_pointwise_choice G z conn det sy hp).2.2.2.2.2
  have back:(actualSpinFrame h)⁻¹=actualSpinCoframe h:=Matrix.inv_eq_left_inv (actual_spin_coframe_dual_exact h hsym pos).1
  change X=(actualRecoveryNativeSpatialFrameBlock (knActualNativeHorizontalSpinTetrad G z))⁻¹ *ᵥ x₀.ofLp at readX
  rw [Lblock,←hh,back] at readX
  exact ⟨qOriginal,UOriginal,gc,x₀.ofLp,affine,norm,readX⟩

#print axioms the_actual_chosen_Gauss_shift_is_the_original_metric_Killing_covector_and_has_the_same_true_normal_lapse_identity_in_its_own_source_room
end
end EMClassification.Tod3.C30RSeatFlux
