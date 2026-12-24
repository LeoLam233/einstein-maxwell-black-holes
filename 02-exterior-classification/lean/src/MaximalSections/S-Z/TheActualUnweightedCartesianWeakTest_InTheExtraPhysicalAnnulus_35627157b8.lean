import C30RTod5AnActualExtraHarmonicCartesianRoomReadsTheSameOldSolvedFillingReferenceVolumeWithoutRechoosingTheGraphAtlasR3
import C30RTod5TheWeakTestFluxDensityOfTheActuallySolvedGraphMovesToItsTrueCartesianRoomWithoutChangingThePhysicalNumeratorR3
import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_TIME_BLOCK_R2

namespace EMClassification.Tod4
open Set Filter Topology Function Matrix
open Tod3.SpinClifford
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

theorem c30rTod5_an_actual_time_preserving_cartesian_rechart_transfers_the_same_graph_pressure_and_the_same_weak_maximal_flux_and_its_measure
    (G H:Cov2)(x y:SpaceTimeModel)(p q:GraphSlopeField)
    (R:SpatialCov2)(U:SpaceModel→ℝ)(F:SpaceModel→SpaceModel)(v:SpaceModel)
    (Fd:DifferentiableAt ℝ F v)(Fu:IsUnit (actualSpatialTransferMatrix (fderiv ℝ F v)).det)
    (UD:DifferentiableAt ℝ U (F v))
    (hr:0<(R (F v)).det)(hg:IsUnit (G x).det)(hh:IsUnit (H y).det)
    (sg:((G x)⁻¹).transpose=(G x)⁻¹)(sh:((H y)⁻¹).transpose=(H y)⁻¹)
    (op:∀ i,p x i=fderiv ℝ U (F v) (endUnitAxis i))
    (np:∀ i,q y i=fderiv ℝ (U∘F) v (endUnitAxis i))
    (met:H y=(actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ F v))).transpose*
      G x*actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ F v)))
    (hn:0<stationaryGraphPressure G p x):
    0<stationaryGraphPressure H q y ∧
    (actualHorizontalChartDensity (actualNativeSpatialMetricPull R F) v)*
      ((∑i:Ix3,p x i*stationaryGraphSpatialFlux G p x i)/actualHorizontalChartDensity R (F v))=
      ∑i:Ix3,q y i*stationaryGraphSpatialFlux H q y i:=by
  classical
  let J:=actualSpatialTransferMatrix (fderiv ℝ F v)
  let K:=J⁻¹
  let B:=actualFillingStationaryBlock J
  let C:=actualFillingStationaryBlock K
  have BC:B*C=1:=by
    dsimp only [B,C]
    rw [actualFilling_stationary_block_product,Matrix.mul_nonsing_inv _ Fu,actualFilling_stationary_block_one]
  have CB:C*B=1:=by
    dsimp only [B,C]
    rw [actualFilling_stationary_block_product,Matrix.nonsing_inv_mul _ Fu,actualFilling_stationary_block_one]
  have form:q y=J.transpose.mulVec (p x):=by
    funext i
    rw [np i,(UD.hasFDerivAt.comp v Fd.hasFDerivAt).fderiv]
    change fderiv ℝ U (F v) (fderiv ℝ F v (endUnitAxis i))=
      ∑j:Ix3,J j i*p x j
    conv_lhs => rw [←sum_smul_endUnitAxis (fderiv ℝ F v (endUnitAxis i))]
    simp only [map_sum,map_smul,smul_eq_mul,J,actual_spatial_transfer_axis,op]
  have graph:actualFillingTimeGraphConormal (q y)=
      B.transpose.mulVec (actualFillingTimeGraphConormal (p x)):=by
    rw [form,actualFilling_stationary_block_conormal_pull_same]
  let t:Ix4→ℝ:=Fin.cases 0 (p x)
  let t':Ix4→ℝ:=Fin.cases 0 (q y)
  have test:t'=B.transpose.mulVec t:=by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · change 0=∑i:Ix4,B i 0*t i
      rw [Fin.sum_univ_succ]
      simp [B,t,actualFillingStationaryBlock]
    · change q y j=∑i:Ix4,B i j.succ*t i
      rw [Fin.sum_univ_succ]
      simpa only [B,t,actualFillingStationaryBlock,Fin.cases_zero,Fin.cases_succ,mul_zero,zero_add]
        using (show q y j=∑i:Ix3,J i j*p x i from congrFun form j)
  have bdet:B.det=J.det:=actualFilling_stationary_block_determinant J
  have Bu:IsUnit B.det:=bdet.symm ▸ Fu
  have newInv:(H y)⁻¹=C*(G x)⁻¹*C.transpose:=by
    have g:=actualInverseMetric_congruence (G x) (H y) B hg hh Bu met
    calc
      _=C*(B*(H y)⁻¹*B.transpose)*C.transpose:=by
        rw [show C*(B*(H y)⁻¹*B.transpose)*C.transpose=
            (C*B)*(H y)⁻¹*(B.transpose*C.transpose) by noncomm_ring,
          ←Matrix.transpose_mul,CB,Matrix.transpose_one,one_mul,mul_one]
      _=_:=by rw [g]
  have hnew:0<stationaryGraphPressure H q y:=by
    have hG:=actualFilling_true_pressure_same_full_conormal_quadratic G p x sg
    have hH:=actualFilling_true_pressure_same_full_conormal_quadratic H q y sh
    dsimp only at hG hH
    rw [hG] at hn
    rw [hH,graph,newInv]
    have T:=(actualFilling_stationary_norm_pressure_transport B C (G x)⁻¹
      (actualFillingTimeGraphConormal (p x)) BC).2
    exact T.symm ▸ hn
  refine ⟨hnew,?_⟩
  let ρ:=actualHorizontalChartDensity R (F v)
  let ρ':=actualHorizontalChartDensity (actualNativeSpatialMetricPull R F) v
  have ρp:0<ρ:=Real.sqrt_pos.2 hr
  have price:ρ'=|B.det| * ρ:=by
    rw [bdet]
    simpa only [J,actual_spatial_transfer_det] using actual_native_spatial_same_volume_density R F v hr.le
  obtain ⟨_,w⟩:=c30rTod5_the_same_original_weak_stationary_test_is_one_scalar_in_both_actual_native_and_harmonic_chart_readings
    G H x y p q B C BC CB hg hh sg sh met graph hnew t t' test ρ ρ' ρp price
  have dp:ρ'≠0:=by
    rw [price]
    exact mul_ne_zero (abs_ne_zero.mpr (isUnit_iff_ne_zero.mp Bu)) ρp.ne'
  have read(G₀:Cov2)(u:GraphSlopeField)(z:SpaceTimeModel):
      chartVolumeDensity G₀ z*(Fin.cases (0:ℝ) (u z) ⬝ᵥ (fun i=>stationaryGraphNormalCoord G₀ u z i))=
       ∑i:Ix3,u z i*stationaryGraphSpatialFlux G₀ u z i:=by
    change chartVolumeDensity G₀ z*(∑i:Ix4,Fin.cases (0:ℝ) (u z) i*stationaryGraphNormalCoord G₀ u z i)=_
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero,zero_mul,zero_add,Fin.cases_succ,Finset.mul_sum,stationaryGraphSpatialFlux]
    apply Finset.sum_congr rfl
    intro k _
    ring
  dsimp only [t,t'] at w
  rw [read,read] at w
  rw [w,mul_comm ρ',div_mul_cancel₀ _ dp]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_an_actual_time_preserving_cartesian_rechart_transfers_the_same_graph_pressure_and_the_same_weak_maximal_flux_and_its_measure
