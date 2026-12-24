import TOD2_NORM_ORIGINAL_LOWER_MOVING_CONE_R2
import TOD2_NORM_ORIGINAL_KID_ROWS_C1
import TOD2_NORM_AFFALLOFF_ACTUAL_WORDS_R2

/-! Same original physical cone for the lower T data, and
uniform actual convergence of its inverse spatial matrix.
This is sufficient for the antipodal exclusion of nonzero L∞. -/
namespace EMClassification
open Matrix Set Filter Function
open scoped BigOperators Topology ContDiff Manifold Matrix
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 1850000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_original_actual_covariant_Killing_cut_cone
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃R≥max H.R 1,∀x:E,R<‖x‖→
      let z := H.normOriginalGlobalKillingRows x
      z 0<0 ∧ normOriginalLowerConePair (H.endMetric x)⁻¹ z<0 := by
  obtain ⟨R,hR,P⟩ := H.norm_original_far_selected_chart_supply
  refine ⟨R,hR,fun x hx=>?_⟩
  let p := H.selectedEnd.ι x
  let G := coordTensor H.g p
  let j := H.endMap p
  let N := H.normOriginalEndNormalWritten p x
  let W := chartForward p p (H.T p)
  let e : Ix4→F := Fin.cases N (fun i=>(fderiv ℝ j x) (endUnitAxis i))
  let z := H.normOriginalGlobalKillingRows x
  obtain ⟨_,xO,out,dom,inv,_⟩ := P x hx
  have hX := out x xO
  have hd := dom x xO
  have ht : j x∈(extChartAt STModel p).target := (extChartAt STModel p).map_source hd
  let conn := actualMetricConnectionAt H.g H.g_smooth H.lorentz p (j x) ht
  obtain ⟨normal,ortho⟩ := H.norm_same_written_end_normal_unit_and_ortho p hX hd
  have r (a : Ix4) : z a=chartB G (j x) W (e a) := by
    have z₀ := H.chartPair p hd (H.T p) (H.normOriginalGlobalCutFrame x a)
    have v := H.norm_original_GlobalFrame_written_exact p x hX hd a
    change chartB G (j x) W (chartForward p p (H.normOriginalGlobalCutFrame x a))=z a at z₀
    rw [v] at z₀
    exact z₀.symm
  have phys : chartB G (j x) W W=H.g p (H.T p) (H.T p) := H.chartPair p hd (H.T p) (H.T p)
  have row := norm_original_Lorentz_pair_in_lower_cut_components G j H.endMetric x N W conn normal ortho
    (H.endMetric_germ p hX hd).self_of_nhds (inv x xO)
  change z 0<0 ∧ normOriginalLowerConePair (H.endMetric x)⁻¹ z<0
  refine ⟨neg_pos.mp (H.actualFarNormalTimeCoeff_pos x hX),?_⟩
  have q : z=(fun a=>chartB G (j x) W (e a)) := funext r
  rw [q,←row,phys]
  exact (H.future_tail x hX).1

theorem ClassificationInput.norm_original_inverse_spatial_end_uniform_identity_rate
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃R≥max H.R 1,∃A>0,∀x:E,R<‖x‖→∀i j:Ix3,
      |((H.endMetric x)⁻¹) i j-(if i=j then 1 else 0)|≤A*‖x‖^(-H.selectedEnd.exponent:ℝ) := by
  let h := H.endMetric
  let K := H.endSecond
  let α := H.selectedEnd.exponent
  have af : AFFalloff H.selectedEnd.R₀ α h K := H.selectedEnd.af
  obtain ⟨d,dp,words⟩ := original_AFFalloff_one_coefficient af
  obtain ⟨R,hR,P⟩ := H.norm_original_far_selected_chart_supply
  refine ⟨R,hR,6*d,by positivity,?_⟩
  intro x hx a b
  obtain ⟨_,xO,out,_,inv,close⟩ := P x hx
  have rp : 0<‖x‖ := zero_lt_one.trans_le (((le_max_right H.R 1).trans hR).trans hx.le)
  have B (i j : Ix3) : |h x i j-(if i=j then 1 else 0)|≤d*‖x‖^(-α:ℝ) := by
    have z := (words x (H.beyond_original_radius.trans (out x xO)) rp).1 i j 0 (by decide)
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Nat.cast_zero,sub_zero] using z
  exact (norm_original_inverse_near_identity_price (h x) (inv x xO) 2 (d*‖x‖^(-α:ℝ))
    (by norm_num) B (norm_original_cut_metric_inverse_uniform (h x) close) a b).trans_eq (by ring)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_original_actual_covariant_Killing_cut_cone
#print axioms EMClassification.ClassificationInput.norm_original_inverse_spatial_end_uniform_identity_rate

