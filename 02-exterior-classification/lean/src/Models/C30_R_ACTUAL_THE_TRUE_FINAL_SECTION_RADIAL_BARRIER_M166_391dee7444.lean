import TOD2_C30R_ACTUAL_THE_SAME_ORIGINAL_DIRAC_SECTION_ITS_ACTUAL_SPATIAL_RADIAL_JET_AND_THE_ORIGINAL_FOUR_METRIC_PAY_THE_RADIAL_CARTAN_BARRIER_WITHOUT_A_SECOND_GAUSS_OR_MAXWELL_GERM_M157
import TOD2_FORWARD_KN_ACTUAL_EACH_ACTUAL_ORIGINAL_SECTION_READS_ITS_OWN_UNIT_NORMAL_POSITIVE_KILLING_LAPSE_AND_ZERO_IMMERSION_MEAN_IN_THE_SAME_HODGE_HE2200B7E08_M138
import integration_tod3.SpinActualOuterScaledMetricFrameBounds

namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

private theorem true_frame_pairing_and_squared_norm_of_the_original_cotangent
    (h:Matrix Ix3 Ix3 ℝ) (d e v x:V3) (n:ℝ) (np:0<n) (sym:∀i j,h i j=h j i)
    (pos:∀w:V3,w≠0→0<spinPhysicalQuadratic h w)
    (Eread:(actualSpinFrame h).transpose *ᵥ d=n • e) (Xread:x=(actualSpinFrame h)⁻¹ *ᵥ v):
    let a:=fun i:Ix3=>d i/n
    (∑i:Ix3,∑j:Ix3,h⁻¹ i j*(a i*a j))=sq3 e ∧ (∑i:Ix3,a i*v i)=dot3 e x:=by
  intro a
  let F:=actualSpinFrame h
  let B:=actualSpinCoframe h
  have FC:F*B=1:=(actual_spin_coframe_dual_exact h sym pos).2
  have fu:IsUnit F.det:=by
    apply isUnit_iff_ne_zero.mpr
    intro zero
    have u:=congrArg Matrix.det FC
    rw [Matrix.det_mul,zero,zero_mul,Matrix.det_one] at u
    exact zero_ne_one u
  have normalized:a=n⁻¹ • d:=by
    funext i
    change d i/n=n⁻¹*d i
    rw [div_eq_mul_inv,mul_comm]
  have fr:F.transpose *ᵥ a=e:=by
    rw [normalized,Matrix.mulVec_smul,Eread,smul_smul,inv_mul_cancel₀ np.ne',one_smul]
  have fv:F *ᵥ x=v:=by
    rw [Xread,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ fu,Matrix.one_mulVec]
  have norm:=actual_spin_outer_frame_dual_norm_same_inverse h a sym pos
  have cross:=actual_spin_transpose_pairing_mulVec F a x
  rw [fr] at norm
  rw [fr,fv] at cross
  constructor
  · refine Eq.trans ?_ norm.symm
    unfold spinPhysicalQuadratic
    refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>?_))
    exact (mul_assoc (h⁻¹ i j) (a i) (a j)).symm
  · simpa only [dot3,Fin.sum_univ_three] using cross.symm

theorem kn_actual_the_squared_radial_energy_and_axial_drift_measured_on_the_original_DOC_come_from_exactly_the_same_true_spin_frame_E_and_X_and_the_same_physical_normal_lapse
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (ν:(q:OrbitSpace H.flow H.outside)→TVec (σ q).val)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ:ℝ)
    (q:OrbitSpace H.flow H.outside) (S₀:ActualPairSlot) (K:M3) (Ef X db:V3) (b:ℝ)
    (mark:KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q S₀ K Ef X db b):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let e:=C.chart q
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let κ:=fun q=>(σ q).val
    let N:=fun q=> -met (κ q) (ν q) (D.a⁻¹ • H.T (κ q))
    let p:=knActualPhysicalOriginalRadialPotential H D
    let A:=knActualFourSectionalReadsForThePhysicalSignedRadialDual H D σ C q
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    (∀z,met (κ z) (ν z) (ν z)= -1) →
    (∀z,∀u:TangentSpace CutModel z,met (κ z) (ν z) (mfderiv CutModel STModel κ z u)=0) → (∀z,0<N z) →
    (∀w:Tangent,w≠0→0<spinPhysicalQuadratic (C.metric q (e q)) w) →
    actualNativeFrameD (C.metric q) (p∘e.symm) (e q)=N q • Ef →
      A.2.1=N q ∧ A.2.2.1=sq3 Ef ∧ A.2.2.2=dot3 Ef X:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro e met κ N p A ss ec ei unit orth np pos dp
  let x:=e q
  let y:=restTimeWrittenSlice 0 x
  let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
  let j:=fun z:E=>(restMassActualProductChartRead W e D.a⁻¹ z).val
  let g:=restMassActualNativeSpacetimeTensorPull j H.g
  let U:=originalU (knActualRawPhysicalMarkedErnst H D ∘ j)
  let δ:=registeredAngleD U (Real.pi/2)
  let G:=registeredAngleMetric g U (fun _=>actualRecoveryNativeGaugeFromOldMetric g δ) (Real.pi/2)
  let h:=C.metric q x
  let d:=fun i:Ix3=>fderiv ℝ (p∘e.symm) x (endUnitAxis i)
  obtain ⟨B,_,read,hy,rot,safe,hC,slots⟩:=mark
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
  have bp:∀w:Tangent,w≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock GB y) w:=by rwa [hb]
  obtain ⟨con,lor,sy,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart B.dom B.metric _ _ _ _ rot safe y hy bp
  have hs(i k:Ix3):h i k=h k i:=by
    rw [←hb]
    exact congrArg (fun m:FourMatrix=>m k.succ i.succ) sy
  let normal:OrbitSpace H.flow H.outside→E:=fun q=>ν q
  let normOn:H.actualOutsideOpen→E:=fun z=>normal (H.actualOrbitProjection z)
  let η:(z:M)→TVec z:=actualRecoveryExtendDOC H (0:E) normOn
  have en(z:OrbitSpace H.flow H.outside):η (κ z)=ν z:=
    (actual_recovery_extended_DOC_read_on_its_physical_source H (0:E) normOn (σ z)).trans (congrArg normal (sec z))
  have uη(z:OrbitSpace H.flow H.outside):met (κ z) (η (κ z)) (η (κ z))= -1:=by rw [en];exact unit z
  have oη(z:OrbitSpace H.flow H.outside)(v:TangentSpace CutModel z):met (κ z) (η (κ z)) (mfderiv CutModel STModel κ z v)=0:=by rw [en];exact orth z v
  have lη(z:OrbitSpace H.flow H.outside):0< -met (κ z) (η (κ z)) (D.a⁻¹ • H.T (κ z)):=by rw [en];exact np z
  have native:= (kn_actual_one_given_raw_positive_Ernst_room_on_the_real_section_reads_its_actual_normal_Killing_lapse_and_mean_curvature_in_the_same_marked_chart H D σ sec η e ss ec ei uη oη lη _ B read _ _ _ rot safe x (e.map_source (C.memSource q)) hy bp).1
  have un:restMassTrueGraphLapse GB y=N q:=by
    change restMassTrueGraphLapse GB y= -met (κ q) (ν q) (D.a⁻¹ • H.T (κ q))
    change restMassTrueGraphLapse GB y= -met (κ (e.symm (e q))) (η (κ (e.symm (e q)))) (D.a⁻¹ • H.T (κ (e.symm (e q)))) at native
    rw [e.left_inv (C.memSource q),en] at native
    exact native
  have nreg:restMassTrueGraphLapse G y=N q:=
    (congrArg (fun m:FourMatrix=>(Real.sqrt (-(m⁻¹ 0 0)))⁻¹) gB).symm.trans un
  have xr:(actualRecoveryTrueProductShift GB y).ofLp=(actualRecoveryTrueProductShift G y).ofLp:=by
    unfold actualRecoveryTrueProductShift restMassTrueGraphNormal restMassTrueGraphLapse
    rw [gB]
  have L:= (kn_actual_the_preferred_triangular_spin_frame_of_the_true_horizontal_metric_is_the_whole_spatial_part_of_an_explicit_original_oriented_normal_tetrad_without_any_further_normalization_or_pointwise_choice GB y con lor sy bp).2.2.2.2.2
  have used:X=(actualSpinFrame h)⁻¹ *ᵥ (actualRecoveryTrueProductShift G y).ofLp:=by
    obtain ⟨_,_,_,_,_,_,_,sh,_,_,_,_,_,_,_⟩:=slots
    change X=(actualRecoveryNativeSpatialFrameBlock (knActualNativeHorizontalSpinTetrad GB y))⁻¹ *ᵥ (actualRecoveryTrueProductShift GB y).ofLp at sh
    rw [L,hb,xr] at sh
    exact sh
  have fr:(actualSpinFrame h).transpose *ᵥ d=N q • Ef:=dp
  have ev:=true_frame_pairing_and_squared_norm_of_the_original_cotangent h d Ef (actualRecoveryTrueProductShift G y).ofLp X (N q) (np q) hs pos fr used
  refine ⟨nreg,?_⟩
  change (∑i:Ix3,∑k:Ix3,h⁻¹ i k*((d i/restMassTrueGraphLapse G y)*(d k/restMassTrueGraphLapse G y)))=sq3 Ef ∧
    (∑i:Ix3,(d i/restMassTrueGraphLapse G y)*(actualRecoveryTrueProductShift G y).ofLp i)=dot3 Ef X
  rw [nreg]
  constructor
  · simpa only [Fin.sum_univ_three] using ev.1
  · simpa only [Fin.sum_univ_three] using ev.2

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_squared_radial_energy_and_axial_drift_measured_on_the_original_DOC_come_from_exactly_the_same_true_spin_frame_E_and_X_and_the_same_physical_normal_lapse
