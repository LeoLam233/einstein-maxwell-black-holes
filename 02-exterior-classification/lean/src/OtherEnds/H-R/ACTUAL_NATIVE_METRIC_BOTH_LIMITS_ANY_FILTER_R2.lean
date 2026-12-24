import TOD6_OTHER_END_ACTUAL_NATIVE_KID_FRAME_INVERSE_BLOCK_R4
import TOD2_NORM_ORIGINAL_INVERSE_ASYMPTOTIC_FRAME
open Set Filter Function
open scoped Topology Manifold Matrix
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The metric and inverse on the same original cut frame converge
to the two genuine flat Lorentz matrices, including the normal slot. -/
theorem OriginalKIDEndContext.actual_other_end_both_native_metric_limits_on_filter
    (Q : OriginalKIDEndContext (M:=M) (S:=S))
    {X : Type*} (l : Filter X) (x : X → SpaceModel) (hX : Tendsto (fun n => ‖x n‖) l atTop) :
    (∀ i j, Tendsto (fun n => Q.actualOtherEndNativeFrameMetric (x n) i j)
      l (𝓝 (Tod4.ηLorentzFour i j))) ∧
    (∀ i j, Tendsto (fun n => (Q.actualOtherEndNativeFrameMetric (x n))⁻¹ i j)
      l (𝓝 (Tod4.ηLorentzFour⁻¹ i j))) := by
  obtain ⟨r,_,hBlock⟩ := Q.actual_other_end_native_metric_is_original_cut_block
  obtain ⟨R,_,hBox⟩ := Q.norm_original_far_selected_chart_supply
  let I := (1 : Matrix Ix3 Ix3 ℝ)
  have hFlat : Tod4.ηLorentzFour = otherEndNormalCutBlock I := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [I,Tod4.ηLorentzFour,Tod3.Recovery.mpChartDiagonal,otherEndNormalCutBlock,Matrix.one_apply] <;> rfl
  have hFlatInv : Tod4.ηLorentzFour⁻¹ = otherEndNormalCutBlock I := by
    rw [hFlat,other_end_normal_cut_block_inverse_reads_same_spatial_inverse I (by simp [I]),show I⁻¹ = I by simp [I]]
  have hMet (i j : Ix3) : Tendsto (fun n => Q.endMetric (x n) i j) l (𝓝 (I i j)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨r₁,_,h₁⟩ := Q.selectedEnd.af.common_zeroth_radius (δ:=ε/2) (half_pos hε)
    filter_upwards [hX.eventually (eventually_gt_atTop r₁)] with n hn
    rw [Real.dist_eq,show I i j = (if i=j then 1 else 0) by simp [I,Matrix.one_apply]]
    exact ((h₁ (x n) hn i j).1).trans_lt (half_lt_self hε)
  have hInv (i j : Ix3) : Tendsto (fun n => (Q.endMetric (x n))⁻¹ i j) l (𝓝 (I i j)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨r₁,_,h₁⟩ := Q.selectedEnd.af.common_zeroth_radius (δ:=ε/54) (by positivity)
    filter_upwards [hX.eventually (eventually_gt_atTop R),hX.eventually (eventually_gt_atTop r₁)] with n hn hn₁
    obtain ⟨_,hO,_,_,hUnit,hClose⟩ := hBox (x n) hn
    have hU := hUnit (x n) hO
    have hI := norm_original_cut_metric_inverse_uniform (Q.endMetric (x n)) hClose
    have hV := norm_original_inverse_near_identity_price _ hU 2 (ε/54) (by norm_num)
      (fun i j => (h₁ (x n) hn₁ i j).1) hI i j
    rw [Real.dist_eq,show I i j = (if i=j then 1 else 0) by simp [I,Matrix.one_apply]]
    exact hV.trans_lt (by linarith)
  have hEval (A : X → Matrix Ix3 Ix3 ℝ)
      (hA : ∀ i j, Tendsto (fun n => A n i j) l (𝓝 (I i j))) (i j : Ix4) :
      Tendsto (fun n => otherEndNormalCutBlock (A n) i j) l
        (𝓝 (otherEndNormalCutBlock I i j)) := by
    refine Fin.cases ?_ (fun i' => ?_) i
    · exact Fin.cases tendsto_const_nhds (fun _ => tendsto_const_nhds) j
    · exact Fin.cases tendsto_const_nhds (fun j' => hA i' j') j
  constructor
  · intro i j
    rw [hFlat]
    exact (hEval (fun n => Q.endMetric (x n)) hMet i j).congr'
      ((hX.eventually (eventually_gt_atTop r)).mono (fun n hn => by simp only [hBlock (x n) hn]))
  · intro i j
    rw [hFlatInv]
    apply (hEval (fun n => (Q.endMetric (x n))⁻¹) hInv i j).congr'
    filter_upwards [hX.eventually (eventually_gt_atTop r),hX.eventually (eventually_gt_atTop R)] with n hn hn'
    obtain ⟨_,hO,_,_,hUnit,_⟩ := hBox (x n) hn'
    simp only [hBlock (x n) hn,other_end_normal_cut_block_inverse_reads_same_spatial_inverse _ (hUnit (x n) hO)]

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.actual_other_end_both_native_metric_limits_on_filter
