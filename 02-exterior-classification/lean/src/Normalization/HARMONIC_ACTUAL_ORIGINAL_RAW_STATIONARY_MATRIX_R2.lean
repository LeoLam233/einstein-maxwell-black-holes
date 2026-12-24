import TOD2_NORM_ACTUAL_NEGATIVE_LIMIT_AND_HORIZON_RAY_REGION_R2
import TOD2_NORM_ORIGINAL_LAPSE_ACTUAL_TWO_JETS_R5
import TOD2_NORM_ACTUAL_NORMALIZED_SPATIAL_JETS_R5
import TOD2_NORM_HARMONIC_ACTUAL_RELATIVE_END_DET_R3

/-! The genuine preharmonic stationary matrix in the original
translated slice. The limiting mixed row is arbitrary. -/
namespace EMClassification
open Set Filter Function
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def ClassificationInput.normOriginalRawStationaryMetricAt
    (H:ClassificationInput (M:=M) (S:=S)) (x:E) : Matrix Ix4 Ix4 ℝ :=
  Fin.cases (Fin.cases (H.normOriginalActualStationarySquare x)
    (fun j=>H.normOriginalGlobalKillingRows x j.succ))
    (fun i=>Fin.cases (H.normOriginalGlobalKillingRows x i.succ) (fun j=>H.endMetric x i j))

def normOriginalRawStationaryFlatMatrix (a:ℝ) (b:Ix3→ℝ) : Matrix Ix4 Ix4 ℝ :=
  Fin.cases (Fin.cases a b) (fun i=>Fin.cases (b i) (fun j=>if i=j then 1 else 0))

theorem ClassificationInput.norm_original_ID_normalized_spatial_reads_same_cut
    (H:ClassificationInput (M:=M) (S:=S)) (x:E) (i j:Ix3) :
    H.normActualNormalizedSpatialMetric (ContinuousLinearMap.id ℝ E) x i j=H.endMetric x i j := by
  have v (i a:Ix3) : endUnitAxis i a=(if i=a then 1 else 0) := rfl
  unfold ClassificationInput.normActualNormalizedSpatialMetric
  simp only [ContinuousLinearMap.id_apply,v]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ B
      simp [Ne.symm B]
    · simp
  · intro a _ A
    exact Finset.sum_eq_zero fun b _=>by simp [Ne.symm A]
  · simp

theorem ClassificationInput.norm_original_selected_stationary_square_limit_negative_for_any_price
    (H:ClassificationInput (M:=M) (S:=S)) (a C R:ℝ)
    (V:∀x:E,R<‖x‖→|H.normOriginalActualStationarySquare x-a|≤C*‖x‖^(-H.selectedEnd.exponent)) :
    a<0 := by
  obtain ⟨δ,δ0,N,Ng⟩ := H.norm_original_stationary_field_uniformly_timelike_near_actual_end
  have Sm : Tendsto (fun r:ℝ=>C*r^(-H.selectedEnd.exponent)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop H.selectedEnd.af.1).const_mul C
  obtain ⟨W,HW⟩ := eventually_atTop.mp (Sm.eventually (Iio_mem_nhds (half_pos δ0)))
  let m:=max (max R N) (max W 0)+1
  have mR : R<m := by
    have q := (le_max_left R N).trans (le_max_left (max R N) (max W 0))
    unfold m;linarith only [q]
  have mN : N≤m := by
    have q := (le_max_right R N).trans (le_max_left (max R N) (max W 0))
    unfold m;linarith only [q]
  have mW : W≤m := by
    have q := (le_max_left W 0).trans (le_max_right (max R N) (max W 0))
    unfold m;linarith only [q]
  have m0 : 0≤m := by
    have q := (le_max_right W 0).trans (le_max_right (max R N) (max W 0))
    unfold m;linarith only [q]
  let x:=m • endUnitAxis (0:Ix3)
  have mx : ‖x‖=m := by
    unfold x
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg m0,norm_original_end_axis_unit,mul_one]
  have v := (abs_le.mp (V x (mx.symm ▸ mR))).1
  rw [mx] at v
  have q : H.normOriginalActualStationarySquare x≤ -δ := Ng x (mx.symm ▸ mN)
  have d : C*m^(-H.selectedEnd.exponent)<δ/2 := HW m mW
  linarith only [v,q,d,δ0]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_original_ID_normalized_spatial_reads_same_cut
#print axioms EMClassification.ClassificationInput.norm_original_selected_stationary_square_limit_negative_for_any_price

