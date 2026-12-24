import TOD2_NORM_HARMONIC_ACTUAL_TRUE_REST_FIXED_FLAT_CONGRUENCE_R4
import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_RAW_STATIONARY_METRIC_TWO_JETS_R3
import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_STATIONARY_PULL_SMOOTH_FIELDS_R2

/-! Original AF data in their true stationary rest chart. The
Minkowski limit, all two jets, and exact physical pullback are
proved on one whole old tail, with no pointwise choice of frame. -/
namespace EMClassification
open Set Filter Function Matrix
open EMClassification.Tod3.ChartCovariance EMClassification.Tod3.RestHarmonic
open scoped Manifold ContDiff Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceModel

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def ClassificationInput.normActualSamePhysicalPreharmonicRestMetric
    (H:ClassificationInput (M:=M) (S:=S)) (a:ℝ) (a0:0<a) (m:E) : Cov2 :=
  actualCoordinatePull (normOriginalRestActualFourFrame a a0 m).symm (H.normRealTailWrittenTensor H.g)

def ClassificationInput.normActualSamePhysicalPreharmonicRestFaraday
    (H:ClassificationInput (M:=M) (S:=S)) (a:ℝ) (a0:0<a) (m:E) : Cov2 :=
  actualCoordinatePull (normOriginalRestActualFourFrame a a0 m).symm (H.normRealTailWrittenTensor H.F)

def ClassificationInput.normActualSamePhysicalPreharmonicRestSpatial
    (H:ClassificationInput (M:=M) (S:=S)) (a:ℝ) (a0:0<a) (m:E) (y:E) : Matrix Ix4 Ix4 ℝ :=
  normActualRestFixedMatrixPull (fluxTransferMatrix (normOriginalRestActualFourFrame a a0 m).symm.toContinuousLinearMap)
    (H.normOriginalRawStationaryMetricAt ((normOriginalRestSpatialFrame m).symm y))

theorem ClassificationInput.norm_actual_preharmonic_space_is_same_original_rest_metric
    (H:ClassificationInput (M:=M) (S:=S)) (a:ℝ) (a0:0<a) (m:E) (z:SpaceTimeModel)
    (X:H.R<‖(normOriginalRestSpatialFrame m).symm (normOriginalRestDensitySpatialCL z)‖) :
    H.normActualSamePhysicalPreharmonicRestMetric a a0 m z=
      H.normActualSamePhysicalPreharmonicRestSpatial a a0 m (normOriginalRestDensitySpatialCL z) := by
  let C:=normOriginalRestActualFourFrame a a0 m
  unfold ClassificationInput.normActualSamePhysicalPreharmonicRestMetric actualCoordinatePull
    ClassificationInput.normActualSamePhysicalPreharmonicRestSpatial normActualRestFixedMatrixPull
  rw [norm_original_rest_four_inverse_jacobian_is_constant,
    H.norm_original_raw_stationary_true_pullback_matrix (C.symm z),
    norm_original_rest_four_inverse_spatial_projection]
  rwa [norm_original_rest_four_inverse_spatial_projection]

set_option maxHeartbeats 2200000 in
theorem ClassificationInput.norm_actual_original_preharmonic_rest_metric_two_jets
    (H:ClassificationInput (M:=M) (S:=S)) :
    ∃a:ℝ,∃a0:0<a,∃m:E,∃R≥H.R,
      (∀i j:Ix4,∃K≥0,NormActualRelativeEndTwoJet
        (fun y=>H.normActualSamePhysicalPreharmonicRestSpatial a a0 m y i j) (originalRestFlatMetric i j)
        {x:E|R<‖x‖} H.selectedEnd.exponent K) ∧
      ∀z:SpaceTimeModel,R<‖normOriginalRestDensitySpatialCL z‖→
        H.normActualSamePhysicalPreharmonicRestMetric a a0 m z=
          H.normActualSamePhysicalPreharmonicRestSpatial a a0 m (normOriginalRestDensitySpatialCL z) := by
  obtain ⟨b,b0,p,T,TT,K,K0,Q⟩ := H.norm_original_raw_stationary_true_metric_two_jets
  let a:=Real.sqrt (-b)
  have a0 : 0<a := Real.sqrt_pos.2 (neg_pos.mpr b0)
  let m:E:=WithLp.toLp 2 (fun i:Ix3=>p i.succ/a)
  have aEq : -(a^2)=b := by rw [Real.sq_sqrt (neg_nonneg.mpr b0.le),neg_neg]
  have Hm : (fun i:Ix3=>a*m i)=fun i=>p i.succ := by
    funext i
    change a*(p i.succ/a)=p i.succ
    field_simp [a0.ne']
  let L:=fluxTransferMatrix (normOriginalRestActualFourFrame a a0 m).symm.toContinuousLinearMap
  let q: E≃L[ℝ]E:=(normOriginalRestSpatialFrame m).symm
  let l:=‖q.symm.toContinuousLinearMap‖
  let R:=(1+l)*T
  have T1 : 1≤T := (le_max_right _ _).trans TT
  have TR : T≤R := by
    have N : 0≤l*T := mul_nonneg (norm_nonneg _) (zero_le_one.trans T1)
    unfold R
    nlinarith only [N]
  have RX (x:E) (X:R<‖x‖) : T<‖q x‖ := by
    have C : ‖x‖≤l*‖q x‖ := by
      simpa only [ContinuousLinearEquiv.coe_coe,q.symm_apply_apply,l] using q.symm.toContinuousLinearMap.le_opNorm (q x)
    by_contra! A
    have P := mul_le_mul_of_nonneg_left A (show 0≤l from norm_nonneg _)
    unfold R at X
    nlinarith only [X,C,P,T1]
  have HR := (le_max_left _ _).trans (TT.trans TR)
  refine ⟨a,a0,m,R,HR,?_,fun z Z=>H.norm_actual_preharmonic_space_is_same_original_rest_metric a a0 m z
    ((le_max_left _ _).trans_lt (TT.trans_lt (RX _ Z)))⟩
  intro i j
  obtain ⟨B,B0,P⟩ := norm_actual_original_fixed_rest_pull_weighted_two_jets q L H.normOriginalRawStationaryMetricAt
    (normOriginalRawStationaryFlatMatrix b (fun i=>p i.succ)) T H.selectedEnd.exponent K
    H.selectedEnd.af.1.le K0.le T1 Q i j
  have C : normActualRestFixedMatrixPull L (normOriginalRawStationaryFlatMatrix b (fun i=>p i.succ))
      =originalRestFlatMetric := by
    rw [←aEq,←Hm]
    exact norm_original_true_constant_rest_congruence_is_Minkowski a a0 m
  rw [C] at P
  exact ⟨B,B0,fun x X=>P x (RX x X)⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_preharmonic_space_is_same_original_rest_metric
#print axioms EMClassification.ClassificationInput.norm_actual_original_preharmonic_rest_metric_two_jets

