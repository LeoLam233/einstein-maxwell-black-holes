import TOD4_ACTUAL_AF_DUAL_FRAME_BOUND_R2
import TOD4_AF_CONTRACTION_ORTHONORMAL_PRICE_R3
import TOD4_ACTUAL_AF_TAIL_CONTINUITY_R3
import TOD2_NORM_ORIGINAL_TAIL_FARADAY_RATE_R7
import TOD2_NORM_ORIGINAL_GLOBAL_KILLING_ROWS

/-! The genuine original AF decay estimate controls both anchored
derivatives. Its sole new input is a uniform bound on the real
original Killing rows, which are proved by the independent KID
transport argument. No asymptotic assumption on either Maxwell
potential is made in this argument. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Manifold Topology BigOperators ContDiff Matrix
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actualOriginalTailDerivative_same_chart
    (H : ClassificationInput (M:=M) (S:=S)) (x : SpaceModel) (hx : H.R<‖x‖)
    (u : SpaceModel) :
    let p := H.selectedEnd.ι x
    fderiv ℝ (H.endMap p) x u = chartForward p p (mfderiv CutModel STModel H.selectedEnd.ι x u) := by
  let p := H.selectedEnd.ι x
  have he := mdifferentiableAt_extChartAt (I:=STModel) (x:=p) (mem_chart_source SpaceTimeModel p)
  change fderiv ℝ ((extChartAt STModel p) ∘ H.selectedEnd.ι) x u = _
  rw [←mfderiv_eq_fderiv,mfderiv_comp x he (H.tailCut_diff hx)]
  rfl

theorem actualOriginalTailContraction_same_chart
    (H : ClassificationInput (M:=M) (S:=S)) (B : MetricField M)
    (x : SpaceModel) (hx : H.R<‖x‖) (u : SpaceModel) :
    let p := H.selectedEnd.ι x
    originalTailMaxwellContraction H B x u =
      chartB (coordTensor B p) (H.endMap p x) (chartForward p p (H.T p))
        (fderiv ℝ (H.endMap p) x u) := by
  let p := H.selectedEnd.ι x
  let q := extChartAt STModel p
  have hp : p ∈ q.source := mem_extChartAt_source p
  have hInv (v : TVec p) :
      mfderiv 𝓘(ℝ,SpaceTimeModel) STModel q.symm (q p) (chartForward p p v) = v :=
    physicalTangent_chart_right_inverse_at_source p p hp v
  change B p (H.T p) (mfderiv CutModel STModel H.selectedEnd.ι x u) =
    chartB (coordTensor B p) (q p) (chartForward p p (H.T p)) (fderiv ℝ (H.endMap p) x u)
  rw [actualOriginalTailDerivative_same_chart H x hx u,chartB_physical]
  rw [q.left_inv hp]
  let d : TVec p := mfderiv CutModel STModel H.selectedEnd.ι x u
  change B p (H.T p) d =
    B p (mfderiv 𝓘(ℝ,SpaceTimeModel) STModel q.symm (q p) (chartForward p p (H.T p)))
      (mfderiv 𝓘(ℝ,SpaceTimeModel) STModel q.symm (q p) (chartForward p p d))
  exact congrArg₂ (fun v w : TVec p => B p v w) (hInv (H.T p)).symm (hInv d).symm

set_option maxHeartbeats 1800000 in
theorem actualOriginalBothTailContractions_decay
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (R₀ C₀ : ℝ) (hC₀ : 0 < C₀)
    (hT : ∀ x : SpaceModel, R₀<‖x‖ → ∀ i : Ix4,|H.normOriginalGlobalKillingRows x i| ≤ C₀) :
    ∃ R ≥ max H.R 1, ∃ C > 0, ∀ x : SpaceModel, R<‖x‖ →
      ‖originalTailMaxwellContraction H H.F x‖ ≤ C*‖x‖^(-1-H.selectedEnd.exponent/2:ℝ) ∧
      ‖originalTailMaxwellContraction H (actualOrientedDual o H.g H.F) x‖ ≤
        C*‖x‖^(-1-H.selectedEnd.exponent/2:ℝ) := by
  obtain ⟨R₁,r₁,MF,hMF,_,_,hF⟩ := H.norm_original_tail_physical_Faraday_Ricci_decay
  obtain ⟨R₂,r₂,hCut⟩ := H.norm_original_far_selected_chart_supply
  let R := max R₀ (max R₁ R₂)
  let A := max (6*C₀) 36
  have hA : 0 < A := (by norm_num : (0:ℝ)<36).trans_le (le_max_right _ _)
  refine ⟨R,r₁.trans ((le_max_left R₁ R₂).trans (le_max_right _ _)),
    (4*A)^2*MF,by positivity,?_⟩
  intro x hx
  let p := H.selectedEnd.ι x
  let j := H.endMap p
  let G := coordTensor H.g p
  let N := H.normOriginalEndNormalWritten p
  let z := j x
  let Y := chartForward p p (H.T p)
  let O := normEndTailGerm H p R₂
  have hx₀ := (le_max_left R₀ (max R₁ R₂)).trans_lt hx
  have hx₁ := ((le_max_left R₁ R₂).trans (le_max_right R₀ (max R₁ R₂))).trans_lt hx
  have hx₂ := ((le_max_right R₁ R₂).trans (le_max_right R₀ (max R₁ R₂))).trans_lt hx
  have hX : H.R<‖x‖ := ((le_max_left H.R (1:ℝ)).trans r₂).trans_lt hx₂
  obtain ⟨ho,hxO,out,dom,inv,close⟩ := hCut x hx₂
  let geom : OriginalCutGeomGerm G j N H.endMetric H.endSecond x :=
    H.norm_original_cut_geometry_actual_germ p O ho out dom inv x hxO
  let q := extChartAt STModel p
  have hp : p ∈ q.source := mem_extChartAt_source p
  have hz : z ∈ q.target := q.map_source hp
  have hOut : q.symm z ∈ H.outside := by
    let w : H.FarLabel := ⟨x,hX⟩
    change q.symm (q p) ∈ H.outside
    rw [q.left_inv hp]
    change H.selectedEnd.ι w.val ∈ H.outside
    rw [←H.actualTailCut_val w]
    exact (H.actualTailCut w).val.property
  let M₀ := actualMetricConnectionAt H.g H.g_smooth H.lorentz p z hz
  obtain ⟨u,hu,hOr,hF₁,_⟩ := hF x hx₁
  let e : Ix4 → SpaceTimeModel := Fin.cases (N x) (fun i => fderiv ℝ j x (u i))
  let W := MF*‖x‖^(-1-H.selectedEnd.exponent/2:ℝ)
  have hW : 0 ≤ W := mul_nonneg hMF.le (Real.rpow_nonneg (norm_nonneg _) _)
  have hOrt : ∀ a b, chartB G z (e a) (e b)=normDFrame a b := hOr
  have hPriceF (a b : Ix4) : |chartB (coordTensor H.F p) z (e a) (e b)|≤W := by
    rw [←norm_frame_pull_reads_actual_cov]
    exact hF₁ a b
  have hPriceDual (a b : Ix4) : |chartB (coordTensor (actualOrientedDual o H.g H.F) p)
      z (e a) (e b)|≤W :=
    actualOrientedDual_orthonormal_bound o H.g H.F H.lorentz H.F_alt p z hz hOut e W hW hOrt hPriceF a b
  have hSmall (a b : Ix3) : |H.endMetric x a b|≤2 := by
    let t : ℝ := if a=b then 1 else 0
    have ht : |t|≤1 := by unfold t;split <;> norm_num
    calc
      _ = |(H.endMetric x a b-t)+t| := by rw [sub_add_cancel]
      _ ≤ |H.endMetric x a b-t|+|t| := abs_add_le _ _
      _ ≤ _ := by linarith only [close a b,ht]
  let L := (chartB G z Y).comp (fderiv ℝ j x)
  have hRead (v : SpaceModel) : L v = originalTailMaxwellContraction H H.g x v :=
    (actualOriginalTailContraction_same_chart H H.g x hX v).symm
  have hAxes (i : Ix3) : |L (endUnitAxis i)|≤C₀ := by
    rw [hRead]
    exact hT x hx₀ i.succ
  have hTframe (i : Ix4) : |chartB G z (e i) Y|≤A := by
    rw [M₀.symm (e i) Y]
    induction i using Fin.cases with
    | zero =>
      have heq : chartB G z Y (e 0) = H.normOriginalGlobalKillingRows x 0 := by
        exact H.chartPair p hp (H.T p) (H.selectedEnd.normal x)
      rw [heq]
      exact (hT x hx₀ 0).trans (by
        have hh : C₀≤6*C₀ := by linarith only [hC₀]
        exact hh.trans (le_max_left _ _))
    | succ i =>
      change |L (u i)|≤A
      exact (originalEndCovector_axis_price L C₀ hAxes (u i)).trans
        ((mul_le_mul_of_nonneg_left (hu i) (by positivity)).trans
        ((show 3*C₀*2=6*C₀ by ring).le.trans (le_max_left _ _)))
  have hCutFrame (v : SpaceModel) (hv : ‖v‖≤1) (i : Ix4) :
      |chartB G z (e i) (fderiv ℝ j x v)|≤A := by
    induction i using Fin.cases with
    | zero =>
      change |chartB G z (N x) (fderiv ℝ j x v)|≤A
      rw [geom.orthogonal.self_of_nhds v,abs_zero]
      exact hA.le
    | succ i =>
      change |chartB G z (fderiv ℝ j x (u i)) (fderiv ℝ j x v)|≤A
      rw [←norm_cut_true_metric_all_slots G j H.endMetric x (u i) v geom.spatial]
      exact (originalEndMetric_same_dual_unit_price _ hSmall (u i) v (hu i) hv).trans (le_max_right _ _)
  have hFinal (B : MetricField M)
      (hB : ∀ a b,|chartB (coordTensor B p) z (e a) (e b)|≤W) :
      ‖originalTailMaxwellContraction H B x‖ ≤ ((4*A)^2*MF)*‖x‖^(-1-H.selectedEnd.exponent/2:ℝ) := by
    rw [mul_assoc]
    apply originalEndCovector_norm_of_unitBall _ _ (mul_nonneg (sq_nonneg _) hW)
    intro v hv
    rw [actualOriginalTailContraction_same_chart H B x hX v]
    exact actualFrame_bilinear_uniform_price G (coordTensor B p) z e hOrt Y
      (fderiv ℝ j x v) A W hA.le hTframe (hCutFrame v hv) hB
  exact ⟨hFinal H.F hPriceF,hFinal (actualOrientedDual o H.g H.F) hPriceDual⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalTailDerivative_same_chart
#print axioms EMClassification.Tod4.actualOriginalTailContraction_same_chart
#print axioms EMClassification.Tod4.actualOriginalBothTailContractions_decay