import TOD6_OTHER_END_ACTUAL_NATIVE_NULL_CONSTRAINT_CUT_ROWS_R2
import TOD6_OTHER_END_ACTUAL_NORMALIZES_SAME_NONZERO_NULL_COVECTOR_EITHER_SIGN
import TOD6_OTHER_END_ACTUAL_NATIVE_BLOCK_INV_SYMM_AND_METRIC_READ
import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_NO_FINITE_ESCAPE_R2
open Set Filter Function
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Either inward sign of the original written horizon constraint
produces the true nonzero normalized raised row on the same far cut. -/
theorem OriginalKIDEndContext.other_end_actual_native_signed_null_normalizes_on_same_marked_cut
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.R, ∀ x : SpaceModel, R < ‖x‖ →
      let p := Q.selectedEnd.ι x
      let i := Q.endMap p
      let z := i x
      let g := chartB (coordTensor Q.raw.g p) z
      let n := Q.normOriginalEndNormalWritten p x
      let A := fderiv ℝ i x
      ∀ (f : SpaceTimeModel → ℝ) (k : SpaceTimeModel) (κ : ℝ),
        DifferentiableAt ℝ f z → k ≠ 0 → g k k = 0 → κ ≠ 0 →
        (∀ w, fderiv ℝ f z w = κ * g k w) →
        ∃ v : SpaceModel, endMatrixPair (Q.endMetric x) v v = 1 ∧ g n k ≠ 0 ∧
          k = (-g n k) • (n+A v) ∧
          (∀ w : SpaceModel, fderiv ℝ (f ∘ i) x w =
             (κ * (-g n k)) * endMatrixPair (Q.endMetric x) v w) := by
  obtain ⟨R,hR,Sup⟩ := Q.norm_original_far_selected_chart_supply
  obtain ⟨R₀,_,Floor⟩ := Q.raw.other_end_arbitrary_metricFloor Q.selectedEnd
  obtain ⟨R₁,_,HL⟩ := Q.other_end_actual_native_block_symm_inv_and_metric_read
  let R₂ := max R (max R₀ R₁)
  refine ⟨R₂,((le_max_left _ _).trans hR).trans (le_max_left _ _),?_⟩
  intro x hx p i z g n A f k κ hf hk0 hk _ hdf
  have hR' : R < ‖x‖ := (le_max_left _ _).trans_lt hx
  have hR₀' : R₀ < ‖x‖ := ((le_max_left _ _).trans (le_max_right R (max R₀ R₁))).trans_lt hx
  have hR₁' : R₁ < ‖x‖ := ((le_max_right _ _).trans (le_max_right R (max R₀ R₁))).trans_lt hx
  obtain ⟨hO,hxO,hFar,hDom,hInv,_⟩ := Sup x hR'
  let O := anyEnd_normEndTailGerm Q p R
  have hm := hDom x hxO
  let G := coordTensor Q.raw.g p
  have hz : z ∈ (extChartAt STModel p).target := (extChartAt STModel p).map_source hm
  let m := actualMetricConnectionAt Q.raw.g Q.raw.g_smooth Q.raw.lorentz p z hz
  have geo := Q.norm_original_cut_geometry_actual_germ p O hO hFar hDom hInv x hxO
  have hn := geo.normal.self_of_nhds
  have hO' := geo.orthogonal.self_of_nhds
  have hSplit (b : SpaceTimeModel) : ∃ v, b = (-g n b) • n + A v := by
    have hD := norm_original_frame_raise_actual_components G i Q.endMetric x n b m hn hO'
      geo.spatial (hInv x hxO)
    refine ⟨normCutRaisedTangential G i Q.endMetric x b,?_⟩
    rwa [m.symm b n] at hD
  have hi : DifferentiableAt ℝ i x :=
    (Q.endMap_smooth p (hFar x hxO) hm).differentiableAt (by simp)
  have hMeasure (u v : SpaceModel) : g (A u) (A v) = endMatrixPair (Q.endMetric x) u v := by
    have Hmat : Q.endMetric x = fun a b => g (A (endUnitAxis a)) (A (endUnitAxis b)) :=
      funext fun a => funext fun b => (geo.spatial a b)
    rw [Hmat]
    exact (endMatrixPair_pullback g A u v).symm
  have hPos (v : SpaceModel) (hv : v ≠ 0) :
      0 < otherEndWrittenBilinearPullback g A v v := by
    change 0 < g (A v) (A v)
    rw [hMeasure,(HL x hR₁').2.2.2,Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric]
    exact (show (0:ℝ) < (1/2)*‖v‖^2 by positivity).trans_le (Floor x hR₀' v)
  obtain ⟨v,hv,hK,hDf⟩ := other_end_actual_normalizes_same_nonzero_null_covector_either_sign
    i x f g (otherEndWrittenBilinearPullback g A) m.symm n k κ
      hi hf hn hO' (fun _ _ => rfl) hSplit hPos hk0 hk hdf
  have hkn : g n k ≠ 0 := by
    intro h0
    apply hk0
    simpa only [h0,neg_zero,zero_smul] using hK
  refine ⟨v, ?_, hkn, hK, fun w => ?_⟩
  · exact (hMeasure v v).symm.trans hv
  · have h := hDf w
    change fderiv ℝ (f ∘ i) x w = (κ * (-g n k)) * g (A v) (A w) at h
    rwa [hMeasure] at h

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_native_signed_null_normalizes_on_same_marked_cut
