import TOD6_HORIZON_ACTUAL_CORNER_DEFINING_TRANSVERSE
import NULL_AREA_BOX_FRAME_R2
import CHRONOLOGY_ACTUAL_CENTERED_DATA_R3

open Set Filter Function
open scoped Topology Manifold RealInnerProductSpace
namespace EMClassification
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel 1 M]

theorem horizon_corner_flux_frame_split_flat_pair (u v : ℝ × SpaceModel) :
    chronologyFlatForm (fluxBoxFrame 1 (by norm_num) u) (fluxBoxFrame 1 (by norm_num) v) =
      normWedgeSplitLorentzPair u v := by
  let J := fluxBoxFrame 1 (by norm_num)
  have h0 (z : ℝ × SpaceModel) : J z 0 = z.1 := by
    change 1 * z.1 = z.1
    simp
  have hS (z : ℝ × SpaceModel) (i : Fin 3) : J z i.succ = z.2 i := by rfl
  change -(J u 0 * J v 0) + ∑ i : Fin 3, J u i.succ * J v i.succ =
    -u.1*v.1+inner ℝ u.2 v.2
  simp only [h0,hS,neg_mul]
  congr 1
  rw [PiLp.inner_apply]
  simp [mul_comm]

/-- Exact actual chart metric read at the old physical horizon graph
center, into the spatial split used to exclude a timelike vector
from the old characteristic tangent hyperplane. -/
theorem horizon_corner_original_center_metric_into_lorentz_split
    (g : MetricField M) (hLor : LorentzSignature g)
    (V : (x : M) → TVec x) (hV : ∀ x, g x (V x) (V x) < 0) (p : M) :
    ∃ L : SpaceTimeModel ≃L[ℝ] (ℝ × SpaceModel), ∀ u v,
      chartB (coordTensor g p) (extChartAt STModel p p) u v =
        normWedgeSplitLorentzPair (L u) (L v) := by
  obtain ⟨A,η,hη,hA,_,_⟩ := chronologyActualCenter_frameAndFuture g hLor V hV p
  let J := fluxBoxFrame 1 (by norm_num)
  let L := A.trans J.symm
  refine ⟨L,?_⟩
  intro u v
  have h := hA (A u) (A v)
  rw [chronologyActualFrameMetric_eval] at h
  let e := extChartAt STModel p
  let z := e p
  change g (e.symm (z+A.symm 0))
      (mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm (z+A.symm 0) (A.symm (A u)))
      (mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm (z+A.symm 0) (A.symm (A v))) = _ at h
  have hz : z + A.symm 0 = z := by rw [map_zero,add_zero]
  rw [hz,A.symm_apply_apply,A.symm_apply_apply] at h
  rw [chartB_physical]
  change g (e.symm z) (mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm z u)
    (mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm z v) =
      normWedgeSplitLorentzPair (J.symm (A u)) (J.symm (A v))
  rw [h,←horizon_corner_flux_frame_split_flat_pair]
  change chronologyFlatForm (A u) (A v) = chronologyFlatForm (J (J.symm (A u))) (J (J.symm (A v)))
  rw [J.apply_symm_apply,J.apply_symm_apply]

end
end EMClassification
#print axioms EMClassification.horizon_corner_flux_frame_split_flat_pair
#print axioms EMClassification.horizon_corner_original_center_metric_into_lorentz_split
