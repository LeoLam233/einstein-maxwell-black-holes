import TOD4_ACTUAL_AF_DUAL_FRAME_BOUND_R2
import TOD4_AF_CONTRACTION_ORTHONORMAL_PRICE_R3
import TOD4_FIXED_CHART_STATIONARY_HODGE_R2
import TOD2_NORM_ORIGINAL_TAIL_FARADAY_RATE_R7
import TOD2_NORM_ORIGINAL_KILLING_ROWS_UNIFORM_R2

/-! Physical contraction bound on the original far cut for
either chart orientation. Section 2 consumes this before
using any orientation on the full domain of outer
communication. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Manifold Topology ContDiff Matrix BigOperators
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 2950000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_local_fixed_both_Maxwell_contraction_price
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃R≥max H.R 1,∃C>0,∀x:E,R<‖x‖→
      let p := H.selectedEnd.ι x
      let z := H.endMap p x
      let V := chartForward p p (H.T p)
      let J := fderiv ℝ (H.endMap p) x
      let g := coordTensor H.g p
      let F := coordTensor H.F p
      ∀s:ℝ,s=1∨s= -1→∀u:E,‖u‖≤1→
        |chartB F z V (J u)|≤C*‖x‖^(-1-H.selectedEnd.exponent/2:ℝ) ∧
        |chartB (writtenFixedHodge g F s) z V (J u)|≤C*‖x‖^(-1-H.selectedEnd.exponent/2:ℝ) := by
  obtain ⟨R₀,r₀,C₀,c₀,Kill⟩ := H.norm_original_Killing_component_uniform_bound
  obtain ⟨R₁,r₁,MF,hMF,_,_,hF⟩ := H.norm_original_tail_physical_Faraday_Ricci_decay
  obtain ⟨R₂,r₂,hCut⟩ := H.norm_original_far_selected_chart_supply
  let R := max R₀ (max R₁ R₂)
  let A := max (6*C₀) 36
  have hA : 0 < A := (by norm_num : (0:ℝ)<36).trans_le (le_max_right _ _)
  refine ⟨R,r₀.le.trans (le_max_left _ _),(4*A)^2*MF,by positivity,?_⟩
  intro x hx p z Y J G F s hs u hu
  have zOn : z=(extChartAt STModel p) p := rfl
  let j := H.endMap p
  let N := H.normOriginalEndNormalWritten p
  let O := normEndTailGerm H p R₂
  have hx₀ := (le_max_left R₀ (max R₁ R₂)).trans_lt hx
  have hx₁ := ((le_max_left R₁ R₂).trans (le_max_right R₀ (max R₁ R₂))).trans_lt hx
  have hx₂ := ((le_max_right R₁ R₂).trans (le_max_right R₀ (max R₁ R₂))).trans_lt hx
  have hX : H.R<‖x‖ := ((le_max_left H.R (1:ℝ)).trans r₂).trans_lt hx₂
  obtain ⟨ho,hxO,out,dom,inv,close⟩ := hCut x hx₂
  let geom : OriginalCutGeomGerm G j N H.endMetric H.endSecond x :=
    H.norm_original_cut_geometry_actual_germ p O ho out dom inv x hxO
  let q := extChartAt STModel p
  have hp : p∈q.source := mem_extChartAt_source p
  have hz : z∈q.target := q.map_source hp
  let M₀ := actualMetricConnectionAt H.g H.g_smooth H.lorentz p z hz
  obtain ⟨U,hU,hOr,hF₁,_⟩ := hF x hx₁
  let e : Ix4→V4 := Fin.cases (N x) (fun i=>J (U i))
  let W := MF*‖x‖^(-1-H.selectedEnd.exponent/2:ℝ)
  have hW : 0≤W := mul_nonneg hMF.le (Real.rpow_nonneg (norm_nonneg _) _)
  have ortho (a b : Ix4) : chartB G z (e a) (e b)=normDFrame a b := hOr a b
  have readF (a b : Ix4) : |chartB F z (e a) (e b)|≤W := by
    rw [←norm_frame_pull_reads_actual_cov]
    exact hF₁ a b
  have readDual (a b : Ix4) : |chartB (writtenFixedHodge G F s) z (e a) (e b)|≤W := by
    rw [←norm_frame_pull_reads_actual_cov,writtenFixedHodge_eq_physical]
    exact physicalPointDual_in_same_frame_bound (G z) (F z) (normFrameRows e) s W hs
      (actualWritten_lorentz_det_negative H.g H.lorentz p hz)
      (fun a b=>coordTensor_skew H.F H.F_alt p z a b) hW
      (norm_frame_gram_from_actual_ortho _ _ e ortho) (fun a b=>by rw [norm_frame_pull_reads_actual_cov];exact readF a b)
      a b
  let L := (chartB G z Y).comp J
  have axes (i : Ix3) : |L (endUnitAxis i)|≤C₀ := by
    have hP := H.chartPair p hp (H.T p) (H.normOriginalGlobalCutFrame x i.succ)
    have E₀ := H.norm_original_GlobalFrame_written_exact p x hX hp i.succ
    change chartForward p p (H.normOriginalGlobalCutFrame x i.succ)=J (endUnitAxis i) at E₀
    change |chartB G z Y (J (endUnitAxis i))|≤C₀
    rw [←E₀]
    change |chartB (coordTensor H.g p) z (chartForward p p (H.T p))
      (chartForward p p (H.normOriginalGlobalCutFrame x i.succ))|≤C₀
    rw [zOn,hP]
    exact Kill x hx₀ i.succ
  have Tframe (i : Ix4) : |chartB G z (e i) Y|≤A := by
    rw [M₀.symm (e i) Y]
    induction i using Fin.cases with
    | zero =>
      have E₀ : chartB G z Y (e 0)=H.normOriginalGlobalKillingRows x 0 :=
        zOn.symm ▸ H.chartPair p hp (H.T p) (H.selectedEnd.normal x)
      rw [E₀]
      exact (Kill x hx₀ 0).trans (by
        have h : C₀≤6*C₀ := by linarith only [c₀]
        exact h.trans (le_max_left _ _))
    | succ i =>
      change |L (U i)|≤A
      exact (originalEndCovector_axis_price L C₀ axes (U i)).trans
        ((mul_le_mul_of_nonneg_left (hU i) (by positivity)).trans
        ((show 3*C₀*2=6*C₀ by ring).le.trans (le_max_left _ _)))
  have hSmall (a b : Ix3) : |H.endMetric x a b|≤2 := by
    let n : ℝ := if a=b then 1 else 0
    have hn : |n|≤1 := by unfold n;split <;> norm_num
    have p := (abs_add_le (H.endMetric x a b-n) n).trans (add_le_add (close a b) hn)
    rw [sub_add_cancel] at p
    linarith only [p]
  have Uframe (i : Ix4) : |chartB G z (e i) (J u)|≤A := by
    induction i using Fin.cases with
    | zero =>
      change |chartB G z (N x) (J u)|≤A
      rw [geom.orthogonal.self_of_nhds u,abs_zero]
      exact hA.le
    | succ i =>
      change |chartB G z (J (U i)) (J u)|≤A
      rw [←norm_cut_true_metric_all_slots G j H.endMetric x (U i) u geom.spatial]
      exact (originalEndMetric_same_dual_unit_price _ hSmall (U i) u (hU i) hu).trans (le_max_right _ _)
  refine ⟨?_,?_⟩
  · exact (actualFrame_bilinear_uniform_price G F z e ortho Y (J u) A W hA.le Tframe Uframe readF).trans_eq
      (by unfold W;ring)
  · exact (actualFrame_bilinear_uniform_price G (writtenFixedHodge G F s) z e ortho Y (J u) A W
      hA.le Tframe Uframe readDual).trans_eq (by unfold W;ring)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_local_fixed_both_Maxwell_contraction_price

