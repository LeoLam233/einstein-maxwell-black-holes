import TOD6_OTHER_END_ACTUAL_NULL_CONSTRAINT_READS_CUT_UNIT_CONORMAL_R2
import TOD6_OTHER_END_ACTUAL_BILINEAR_PULLBACK_R2
import TOD2_ANY_END_KID_20_R3
import TOD2_NORM_ORIGINAL_INVERSE_ASYMPTOTIC_FRAME
open Set Filter Function
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Same marked native cut, including at an end whose stationary
field is spacelike. An arbitrary normalized true ambient null
conormal reads exactly in the same physical cut metric. -/
theorem OriginalKIDEndContext.other_end_actual_native_NULL_constraint_reads_cut_rows
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.R, ∀ x : SpaceModel, R < ‖x‖ →
      let p := Q.selectedEnd.ι x
      let i := Q.endMap p
      let z := i x
      let g := chartB (coordTensor Q.raw.g p) z
      let n := Q.normOriginalEndNormalWritten p x
      let A := fderiv ℝ i x
      ∀ (f : SpaceTimeModel → ℝ) (k : SpaceTimeModel) (κ : ℝ),
        DifferentiableAt ℝ f z →
        g n k = -1 → g k k = 0 →
        (∀ w, fderiv ℝ f z w = κ * g k w) →
        ∃ v : SpaceModel, g (A v) (A v) = 1 ∧ k = n+A v ∧
          ∀ w : SpaceModel, fderiv ℝ (f ∘ i) x w = κ * g (A v) (A w) := by
  obtain ⟨R,hR,Sup⟩ := Q.norm_original_far_selected_chart_supply
  refine ⟨R,(le_max_left _ _).trans hR,?_⟩
  intro x hx p i z g n A f k κ hf hnk hk hdf
  obtain ⟨hO,hxO,hFar,hDom,hInv,_⟩ := Sup x hx
  let O := anyEnd_normEndTailGerm Q p R
  have hm := hDom x hxO
  let G := coordTensor Q.raw.g p
  have hz : z ∈ (extChartAt STModel p).target := (extChartAt STModel p).map_source hm
  let m := actualMetricConnectionAt Q.raw.g Q.raw.g_smooth Q.raw.lorentz p z hz
  have geo := Q.norm_original_cut_geometry_actual_germ p O hO hFar hDom hInv x hxO
  have hn := geo.normal.self_of_nhds
  have hO' := geo.orthogonal.self_of_nhds
  have hdec := norm_original_frame_raise_actual_components G i Q.endMetric x n k m hn hO' geo.spatial (hInv x hxO)
  have hSplit : ∃ v, k = (-g n k) • n + A v := by
    refine ⟨normCutRaisedTangential G i Q.endMetric x k,?_⟩
    rwa [m.symm k n] at hdec
  have hi : DifferentiableAt ℝ i x :=
    (Q.endMap_smooth p (hFar x hxO) hm).differentiableAt (by simp)
  exact other_end_actual_null_constraint_reads_cut_unit_conormal i x f g
    (otherEndWrittenBilinearPullback g A) m.symm n k κ hi hf hn hO'
    (fun _ _ => rfl) hSplit hnk hk hdf

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_native_NULL_constraint_reads_cut_rows


