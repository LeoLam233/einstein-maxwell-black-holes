import TOD4_ACTUAL_ORIENTATION_R6
import DOC_ACTUAL_TAIL_COORDINATE_INVERSE_R4
import TOD6_WEIGHTED_GRAPH_DENSITY_READ_R2
import DOC_ACTUAL_DISTINGUISHED_ORBIT_END

/-! Pin the global orientation by the original selected far end, with
the actual future time direction first and the unchanged spatial labels. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Manifold Topology BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actualExteriorOrientation_positiveFrame
    (H : ClassificationInput (M:=M) (S:=S)) (y : H.outside)
    (J : SpaceTimeModel →L[ℝ] SpaceTimeModel) (hJ : (writtenCoordMatrix J).det ≠ 0) :
    ∃ o : ActualOrientationOn H.outside,
      0 < o.sign y.val (extChartAt STModel y.val y.val) * (writtenCoordMatrix J).det := by
  rcases lt_or_gt_of_ne hJ with hn | hp
  · obtain ⟨o,ho⟩ := actualExteriorOrientation H y false
    refine ⟨o,?_⟩
    rw [ho]
    simpa [signFromSheet] using neg_pos.mpr hn
  · obtain ⟨o,ho⟩ := actualExteriorOrientation H y true
    refine ⟨o,?_⟩
    rw [ho]
    simpa [signFromSheet] using hp

def originalEndWrittenFrame
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (t : ℝ) (x : SpaceModel) :
    SpaceTimeModel →L[ℝ] SpaceTimeModel :=
  (fderiv ℝ (H.tailWrite p) (t,x)).comp (fluxBoxFrame 1 (by norm_num)).symm.toContinuousLinearMap

theorem originalEndWrittenFrame_det_ne_zero
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (t : ℝ) (x : SpaceModel)
    (hx : H.R < ‖x‖) (hF : H.TailFloor x)
    (hp : H.tailSweep (t,x) ∈ (extChartAt STModel p).source) :
    (writtenCoordMatrix (originalEndWrittenFrame H p t x)).det ≠ 0 := by
  obtain ⟨D,hD⟩ := H.tailWrite_leftInverse p hx hF hp
  let P := fluxBoxFrame 1 (by norm_num)
  let L := P.toContinuousLinearMap.comp D
  let J := originalEndWrittenFrame H p t x
  have hj : L.comp J = ContinuousLinearMap.id ℝ SpaceTimeModel := by
    apply ContinuousLinearMap.ext
    intro v
    change P (D (fderiv ℝ (H.tailWrite p) (t,x) (P.symm v))) = v
    rw [hD (P.symm v),P.apply_symm_apply]
  have h1 : (writtenCoordMatrix L).det * (writtenCoordMatrix J).det = 1 := by
    rw [← Matrix.det_mul,← writtenCoordMatrix_mul,hj,writtenCoordMatrix_id,Matrix.det_one]
  intro h0
  change (writtenCoordMatrix J).det = 0 at h0
  rw [h0,mul_zero] at h1
  exact zero_ne_one h1

theorem originalExteriorOrientation_selectedEnd
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃ x : SpaceModel, ∃ _hx : H.R < ‖x‖, ∃ p : H.outside, p.val = H.tailSweep (0,x) ∧
      ∃ o : ActualOrientationOn H.outside,
      0 < o.sign p.val (extChartAt STModel p.val p.val) *
        (writtenCoordMatrix (originalEndWrittenFrame H p.val 0 x)).det := by
  obtain ⟨R,hR,hF⟩ := H.tailSpatial_floor
  have hr0 : 0 ≤ R := (H.selectedEnd.R₀_pos.le.trans H.beyond_original_radius.le).trans hR
  obtain ⟨x,hx⟩ := (actualFarSpatialTail_pathConnected R hr0).nonempty
  have hx' : H.R < ‖x‖ := hR.trans_lt hx
  let a : H.FarLabel := ⟨x,hx'⟩
  let p : H.outside := (H.actualTailCut a).val
  have hp : p.val = H.tailSweep (0,x) := by
    rw [ClassificationInput.tailSweep,H.flow.zero]
    exact H.actualTailCut_val a
  have hp' : H.tailSweep (0,x) ∈ (extChartAt STModel p.val).source :=
    hp ▸ mem_extChartAt_source p.val
  have hDet := originalEndWrittenFrame_det_ne_zero H p.val 0 x hx' (hF x hx) hp'
  obtain ⟨o,ho⟩ := actualExteriorOrientation_positiveFrame H p
    (originalEndWrittenFrame H p.val 0 x) hDet
  exact ⟨x,hx',p,hp,o,ho⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualExteriorOrientation_positiveFrame
#print axioms EMClassification.Tod4.originalEndWrittenFrame_det_ne_zero
#print axioms EMClassification.Tod4.originalExteriorOrientation_selectedEnd