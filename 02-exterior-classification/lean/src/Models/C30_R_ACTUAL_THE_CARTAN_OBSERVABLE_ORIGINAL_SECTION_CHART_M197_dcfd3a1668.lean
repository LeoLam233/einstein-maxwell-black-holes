import TOD2_C30R_ACTUAL_THE_TRUE_FINAL_SECTION_NORMAL_AND_THE_SAME_REGISTERED_DIRAC_FRAME_IDENTIFY_THE_SPATIAL_ENERGY_AND_CARTAN_COMPONENT_IN_THE_ORIGINAL_SPACETIME_RADIAL_BARRIER_M166
import TOD2_FORWARD_KN_ACTUAL_THE_SINGLE_ORIGINAL_GRAPH_AND_THE_MIXED_ROW_OF_ITS_FOUR_METRIC_REGISTER_THE_INTRINSIC_PHYSICAL_AXIAL_SCALAR_AS_A_GERM_IN_EACH_SPACETIME_ROOM_M64

/-! The axial observable produced by the original Dirac book is an intrinsic
function on the original orbit space.  Its value is the contraction of the
actual log-potential with the actual stationary shift on every registered
chart, not just the preferred spin frame at the local centre. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry
  StationaryRicci StationaryTransform SpatialChartCovariance EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_Cartan_quantity_measured_in_the_one_chosen_true_Dirac_frame_at_each_original_orbit_is_literally_the_intrinsic_axial_scalar_of_the_same_section_and_is_its_actual_native_shift_contraction_on_the_entire_target_of_every_other_chart
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (ν:(q:OrbitSpace H.flow H.outside)→TVec (σ q).val)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ:ℝ)
    (S₀:OrbitSpace H.flow H.outside→ActualPairSlot) (K:OrbitSpace H.flow H.outside→M3)
    (Ef X db:OrbitSpace H.flow H.outside→V3) (b:OrbitSpace H.flow H.outside→ℝ)
    (mark:∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (S₀ q) (K q) (Ef q) (X q) (db q) (b q)):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let N:=fun q=> -met (κ q) (ν q) (D.a⁻¹ • H.T (κ q))
    let p:=knActualPhysicalOriginalRadialPotential H D
    let u:=fun q=>Real.log (p q+N q)
    let ξ:=knActualOriginalSectionCovector C κ (fun z=>met z (D.a⁻¹ • H.T z))
    let a:=fun q=>dot3 (Ef q) (X q)
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀q,met (κ q) (ν q) (ν q)= -1) →
    (∀q,∀v:TangentSpace CutModel q,met (κ q) (ν q) (mfderiv CutModel STModel κ q v)=0) → (∀q,0<N q) →
    (∀q,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric q (C.chart q q)) v) →
    (∀q,actualNativeFrameD (C.metric q) (p∘(C.chart q).symm) (C.chart q q)=N q • Ef q) →
    (∀q,let e:=C.chart q
      HasFDerivAt (u∘e.symm) ((N q)⁻¹ • fderiv ℝ (p∘e.symm) (e q)) (e q)) →
    (∀q,ContDiffOn ℝ ∞ (u∘(C.chart q).symm) (C.chart q).target) →
      a=actualRecoveryAtlasAxialScalar C u ξ ∧
      ∀q,EqOn (a∘(C.chart q).symm)
        (actualRecoveryAxialElectricRead (u∘(C.chart q).symm) (actualNativeRaiseCovector (C.metric q) (ξ q))) (C.chart q).target:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro κ met N p u ξ a ss ec ei unit orth np pos dp jet us
  have own(q:OrbitSpace H.flow H.outside):a q=actualRecoveryAtlasAxialScalar C u ξ q:=by
    let e:=C.chart q
    let x:=e q
    let v:=restTimeWrittenSlice 0
    let y:=v x
    let j:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e D.a⁻¹ z).val
    let g:=restMassActualNativeSpacetimeTensorPull j H.g
    let U:=originalU (knActualRawPhysicalMarkedErnst H D ∘ j)
    let δ:=registeredAngleD U (Real.pi/2)
    let G:=registeredAngleMetric g U (fun _=>actualRecoveryNativeGaugeFromOldMetric g δ) (Real.pi/2)
    let h:=C.metric q x
    let A:=knActualFourSectionalReadsForThePhysicalSignedRadialDual H D σ C q
    obtain ⟨nreg,_,measure⟩:=kn_actual_the_squared_radial_energy_and_axial_drift_measured_on_the_original_DOC_come_from_exactly_the_same_true_spin_frame_E_and_X_and_the_same_physical_normal_lapse H D σ sec ν C θ q (S₀ q) (K q) (Ef q) (X q) (db q) (b q) (mark q) ss (ec q) (ei q) unit orth np (pos q) (dp q)
    change restMassTrueGraphLapse G y=N q at nreg
    change A.2.2.2=a q at measure
    obtain ⟨B,_,read,hy,rot,safe,hC,_⟩:=mark q
    let GB:=registeredAngleMetric B.metric U (fun _=>actualRecoveryNativeGaugeFromOldMetric B.metric δ) (Real.pi/2)
    have gm:B.metric y=g y:=by
      change B.pullOriginal H.g y=restMassActualNativeSpacetimeTensorPull j H.g y
      rw [←show (fun z:E=>(B.read z).val)=j from funext read]
      exact kn_actual_a_true_affine_stationary_chart_reads_an_arbitrary_physical_tensor_on_its_own_four_manifold_derivative_columns B H.g y hy
    have gB:GB y=G y:=by
      change actualRankMetric (B.metric y) stationTime (actualRecoveryNativeGaugeFromOldMetric B.metric δ y) (δ y)=
        actualRankMetric (g y) stationTime (actualRecoveryNativeGaugeFromOldMetric g δ y) (δ y)
      unfold actualRecoveryNativeGaugeFromOldMetric
      rw [gm]
    have hb:restMassPhysicalSpatialBlock GB y=h:=hC.symm
    have bp:∀w:Tangent,w≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock GB y) w:=by rw [hb];exact pos q
    obtain ⟨con,lor,sy,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart B.dom B.metric _ _ _ _ rot safe y hy bp
    have hs:∀i j,h i j=h j i:=by
      intro i j;rw [←hb];exact congrArg (fun m:FourMatrix=>m j.succ i.succ) sy
    have good:1+g y 0 0≠0:=by rw [←gm];exact (safe y hy).ne'
    have mix0:ξ q x=fun i:Ix3=>G y 0 i.succ:=(kn_actual_the_original_section_itself_measures_the_true_transformed_four_metric_spatial_restriction_and_covariant_shift_on_whole_registered_open_charts H D σ sec C q x ss (ei q) (e.map_source (C.memSource q)) good).2
    have xr:(actualRecoveryTrueProductShift GB y).ofLp=(actualRecoveryTrueProductShift G y).ofLp:=by
      unfold actualRecoveryTrueProductShift restMassTrueGraphNormal restMassTrueGraphLapse
      rw [gB]
    have low:ξ q x=h *ᵥ (actualRecoveryTrueProductShift G y).ofLp:=by
      rw [←xr,←hb,mix0]
      funext i
      rw [←gB]
      exact actual_recovery_the_true_mixed_metric_row_is_the_covariant_spatial_shift_at_every_node GB y con lor sy bp i
    have raised:actualNativeRaiseCovector (C.metric q) (ξ q) x=(actualRecoveryTrueProductShift G y).ofLp:=by
      change h⁻¹ *ᵥ (ξ q x)=_
      rw [low,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (actual_native_spin_h_det_unit h hs (pos q)),Matrix.one_mulVec]
    have dj:actualRecoveryLogDifferentialAxis (u∘e.symm) x=(fun i:Ix3=>fderiv ℝ (p∘e.symm) x (endUnitAxis i)/N q):=by
      funext i
      change fderiv ℝ (u∘e.symm) x (endUnitAxis i)=_
      rw [(jet q).fderiv]
      change (N q)⁻¹*(fderiv ℝ (p∘e.symm) x (endUnitAxis i))=_
      rw [div_eq_mul_inv,mul_comm]
    rw [←measure]
    change (∑i:Ix3,(fderiv ℝ (p∘e.symm) x (endUnitAxis i)/restMassTrueGraphLapse G y)*(actualRecoveryTrueProductShift G y).ofLp i)=dot3 (actualRecoveryLogDifferentialAxis (u∘e.symm) x) (actualNativeRaiseCovector (C.metric q) (ξ q) x)
    rw [nreg,raised,dj]
    simp only [dot3,Fin.sum_univ_three]
  have smooth:∀q z,z∈(C.chart q).target→MDifferentiableAt CutModel STModel (κ∘(C.chart q).symm) z:=by
    intro q z hz
    have aκ:ContMDiff CutModel STModel ∞ κ:=(contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp ss
    exact (aκ.contMDiffAt.comp z ((ei q).contMDiffAt ((C.chart q).open_target.mem_nhds hz))).mdifferentiableAt (by simp)
  have cov:=kn_actual_pulling_one_original_spacetime_covector_to_the_same_true_section_produces_all_native_shift_component_transitions_without_a_registration_axiom C κ (fun z=>met z (D.a⁻¹ • H.T z)) smooth
  refine ⟨funext own,?_⟩
  intro q z hz
  let e:=C.chart q
  let w:=e.symm z
  have ew:e w=z:=e.right_inv hz
  have wd:DifferentiableAt ℝ (u∘e.symm) (e w):=by rw [ew];exact ((us q).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  have id:=actual_recovery_original_axial_scalar_same_in_each_physical_chart C u ξ cov w q w (C.memSource w) (e.map_target hz) wd
  change actualRecoveryAtlasAxialScalar C u ξ w=actualRecoveryAxialElectricRead (u∘e.symm) (actualNativeRaiseCovector (C.metric q) (ξ q)) (e w) at id
  rw [ew] at id
  exact (own w).trans id

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_Cartan_quantity_measured_in_the_one_chosen_true_Dirac_frame_at_each_original_orbit_is_literally_the_intrinsic_axial_scalar_of_the_same_section_and_is_its_actual_native_shift_contraction_on_the_entire_target_of_every_other_chart
