import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_TRUE_INDUCED_POSITIVITY_R2
import TOD4_TOD5_GRAPH_ACTUAL_THE_ORIGINAL_FILLED_STATIONARY_METRIC_ITSELF_PRODUCES_ITS_TRUE_STATIC_BASE_SHIFT_AND_EXACT_ADM_HOMOTOPY_R4

namespace EMClassification.Tod4
open Set Function Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff BigOperators
noncomputable section

theorem c30rLead14_written_nonsingular_matrix_is_its_own_continuous_coordinate_equiv
    (K : Matrix Ix4 Ix4 ℝ) (D : IsUnit K.det) :
    ∃ E : SpaceTimeModel≃L[ℝ]SpaceTimeModel, ∀ a,E a=actualFillingHeightMatrixApply K a := by
  let J := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Ix4=>ℝ)).toLinearEquiv
  let f : SpaceTimeModel→ₗ[ℝ]SpaceTimeModel :=
    J.symm.toLinearMap.comp (K.toLin'.comp J.toLinearMap)
  have r (v : SpaceTimeModel) : f v=actualFillingHeightMatrixApply K v := rfl
  have I : Injective f := by
    intro a b h
    have p := congrArg (fun x : SpaceTimeModel=>K⁻¹ *ᵥ (fun i=>x i)) h
    change K⁻¹ *ᵥ (K *ᵥ (fun i=>a i))=K⁻¹ *ᵥ (K *ᵥ (fun i=>b i)) at p
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ D,
      Matrix.one_mulVec,Matrix.one_mulVec] at p
    ext i
    exact congrFun p i
  let E := (LinearEquiv.ofBijective f
    ⟨I,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=f) rfl).mp I⟩).toContinuousLinearEquiv
  exact ⟨E,r⟩

set_option maxHeartbeats 0 in
/-- The real original stationary metric determines Lorentz frames
for every parameter of its exact ADM shear, not merely a small
abstract neighborhood of one solution. -/
theorem c30rLead14_one_real_filled_Lorentz_metric_pays_the_entire_ADM_family_signature
    {B : Type*} [TopologicalSpace B] (A : ActualSpatialMetricAtlas B)
    (D : ActualFillingNativeADMAtlas A) (s : ℝ)
    (F : ∀ p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt s p (actualFillingNativeADMRead p y)) a b=
        graphMinkowskiPair (J a) (J b)) :
    ∀ t p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt t p (actualFillingNativeADMRead p y)) a b=
        graphMinkowskiPair (J a) (J b) := by
  intro t p y Y
  let x := actualFillingNativeADMRead p y
  let G := D.metricAt s p x
  let C := actualFillingADMShear (D.shift p y) (t-s)
  have gD : G.det<0 := (actualFilling_native_ADM_metric_same_negative_and_symmetric D s p y Y).1
  have gU : IsUnit G.det := isUnit_iff_ne_zero.mpr gD.ne
  have E : D.metricAt t p x=actualFillingADMShiftMatrix G (D.shift p y) (t-s) := by
    dsimp only [G,x]
    rw [actualFilling_native_ADM_metric_reads_same_spatial_slot,
      actualFilling_native_ADM_metric_reads_same_spatial_slot,
      actualFilling_true_original_ADM_shear_changes_only_the_same_shift_parameter]
    have eq : s+(t-s)=t := by ring
    rw [eq]
  have M : D.metricAt t p x=C.transpose*G*C := by
    rw [E]
    unfold actualFillingADMShiftMatrix actualRankMetric
    simp only [one_smul,C,actualFillingADMShear]
  have h : (C.transpose*G*C).det=G.det := by
    rw [←M,E]
    exact (actualFilling_shift_same_true_density_and_inverse_time_slot G (D.shift p y) (t-s) gU).1
  have k0 : C.det≠0 := by
    intro bad
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,bad,zero_mul,mul_zero] at h
    exact gD.ne h.symm
  obtain ⟨P,Pr⟩ := c30rLead14_written_nonsingular_matrix_is_its_own_continuous_coordinate_equiv C
    (isUnit_iff_ne_zero.mpr k0)
  obtain ⟨J,Jr⟩ := F p y Y
  refine ⟨P.trans J,?_⟩
  intro a b
  change actualFillingPair4 (D.metricAt t p x) a b=graphMinkowskiPair (J (P a)) (J (P b))
  rw [M,actualFilling_matrix_pair_same_congruence,←Pr,←Pr]
  exact Jr (P a) (P b)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_one_real_filled_Lorentz_metric_pays_the_entire_ADM_family_signature
