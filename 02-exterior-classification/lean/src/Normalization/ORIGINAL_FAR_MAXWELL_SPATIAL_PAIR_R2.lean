import TOD2_NORM_LOCAL_FIXED_ORIGINAL_FAR_MAXWELL_PRICE_R4

/-! The n-adapted Maxwell estimate also prices two arbitrary
original tangent vectors. This supplies the spatial rows of F
after the fixed null-limit rotation, not just i_T F. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Manifold Topology Matrix BigOperators ContDiff
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 3800000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace V4 M] [ChartedSpace E S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_local_fixed_both_Maxwell_spatial_pair_price
    (H:ClassificationInput (M:=M) (S:=S)) :
    ∃R≥max H.R 1,∃C>0,∀x:E,R<‖x‖→
      let p := H.selectedEnd.ι x
      let z := H.endMap p x
      let J := fderiv ℝ (H.endMap p) x
      let G := coordTensor H.g p
      let F := coordTensor H.F p
      ∀s:ℝ,s=1∨s= -1→∀u v:E,‖u‖≤1→‖v‖≤1→
        |chartB F z (J u) (J v)|≤C*‖x‖^(-1-H.selectedEnd.exponent/2:ℝ) ∧
        |chartB (writtenFixedHodge G F s) z (J u) (J v)|≤C*‖x‖^(-1-H.selectedEnd.exponent/2:ℝ) := by
  obtain ⟨R₁,r₁,MF,hMF,_,_,hF⟩ := H.norm_original_tail_physical_Faraday_Ricci_decay
  obtain ⟨R₂,r₂,hCut⟩ := H.norm_original_far_selected_chart_supply
  let R := max R₁ R₂
  let A : ℝ := 36
  have A0:0≤A := by norm_num [A]
  refine ⟨R,r₂.trans (le_max_right _ _),(4*A)^2*MF,by positivity,?_⟩
  intro x hx p z J G F s hs u v hu hv
  let j := H.endMap p
  let N := H.normOriginalEndNormalWritten p
  let O := normEndTailGerm H p R₂
  have hx₁ := (le_max_left R₁ R₂).trans_lt hx
  have hx₂ := (le_max_right R₁ R₂).trans_lt hx
  obtain ⟨ho,hxO,out,dom,inv,close⟩ := hCut x hx₂
  let geom : OriginalCutGeomGerm G j N H.endMetric H.endSecond x :=
    H.norm_original_cut_geometry_actual_germ p O ho out dom inv x hxO
  let q := extChartAt STModel p
  have hp:p∈q.source := mem_extChartAt_source p
  have hz:z∈q.target := q.map_source hp
  obtain ⟨U,hU,hOr,hF₁,_⟩ := hF x hx₁
  let e : Ix4→V4 := Fin.cases (N x) (fun i=>J (U i))
  let W := MF*‖x‖^(-1-H.selectedEnd.exponent/2:ℝ)
  have W0 : 0≤W := mul_nonneg hMF.le (Real.rpow_nonneg (norm_nonneg _) _)
  have ortho (a b:Ix4) : chartB G z (e a) (e b)=normDFrame a b := hOr a b
  have readF (a b:Ix4) : |chartB F z (e a) (e b)|≤W := by
    rw [←norm_frame_pull_reads_actual_cov]
    exact hF₁ a b
  have readDual (a b:Ix4) : |chartB (writtenFixedHodge G F s) z (e a) (e b)|≤W := by
    rw [←norm_frame_pull_reads_actual_cov,writtenFixedHodge_eq_physical]
    exact physicalPointDual_in_same_frame_bound (G z) (F z) (normFrameRows e) s W hs
      (actualWritten_lorentz_det_negative H.g H.lorentz p hz)
      (fun a b=>coordTensor_skew H.F H.F_alt p z a b) W0
      (norm_frame_gram_from_actual_ortho _ _ e ortho) (fun a b=>by rw [norm_frame_pull_reads_actual_cov];exact readF a b)
      a b
  have hSmall (a b:Ix3) : |H.endMetric x a b|≤2 := by
    let n:ℝ := if a=b then 1 else 0
    have hn : |n|≤1 := by unfold n;split <;> norm_num
    have h := (abs_add_le (H.endMetric x a b-n) n).trans (add_le_add (close a b) hn)
    rw [sub_add_cancel] at h
    linarith only [h]
  have price (w:E) (hw:‖w‖≤1) (a:Ix4) : |chartB G z (e a) (J w)|≤A := by
    induction a using Fin.cases with
    | zero =>
      change |chartB G z (N x) (J w)|≤A
      rw [geom.orthogonal.self_of_nhds w,abs_zero]
      exact A0
    | succ i =>
      change |chartB G z (J (U i)) (J w)|≤A
      rw [←norm_cut_true_metric_all_slots G j H.endMetric x (U i) w geom.spatial]
      exact originalEndMetric_same_dual_unit_price _ hSmall (U i) w (hU i) hw
  refine ⟨?_,?_⟩
  · exact (actualFrame_bilinear_uniform_price G F z e ortho (J u) (J v) A W A0
      (price u hu) (price v hv) readF).trans_eq (by unfold W;ring)
  · exact (actualFrame_bilinear_uniform_price G (writtenFixedHodge G F s) z e ortho (J u) (J v) A W A0
      (price u hu) (price v hv) readDual).trans_eq (by unfold W;ring)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_local_fixed_both_Maxwell_spatial_pair_price
