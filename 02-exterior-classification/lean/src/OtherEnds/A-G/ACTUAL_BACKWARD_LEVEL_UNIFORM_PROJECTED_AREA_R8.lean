import TOD6_OTHER_END_ACTUAL_REVERSE_SHARED_RAY_REGION
import TOD6_OTHER_END_ACTUAL_FORWARD_LEVEL_UNIFORM_PROJECTED_AREA_R8
open Set Filter Function MeasureTheory
open scoped Topology Manifold ENNReal
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)}

theorem other_end_actual_backward_arrival_level_uniform_projected_area
    (A : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (proj : SpaceModel →L[ℝ] LabelPlane) (hProj : ∀ v, ‖proj v‖ ≤ ‖v‖)
    (x₀ : H.outside) (origin : SpaceModel) (hOrigin : H.R < ‖origin‖)
    {R : ℝ} (hR : H.R < R) (hs : H.horizonTimeReverse.GoodSphere R) (a₀ : ActualEndUnitSphere) :
    ∃ (C : ENNReal) (r₀ : ℝ), C < (⊤ : ENNReal) ∧ A.R₀ < r₀ ∧
      ∀ r > r₀, ∀ t : ℝ,
        volume (proj '' {x : SpaceModel | r ≤ ‖x‖ ∧ ∃ p : H.outside, A.ι x = p.val ∧
            p.val ∈ H.rayRegion R ∧ H.otherEndActualBackwardArrival (range (H.actualSphereChart hR)) p = t})
          ≤ C := by
  let B := horizon_actual_end_reverse H.g H.timeDirection A
  have hR' : H.horizonTimeReverse.R < R := hR
  obtain ⟨C,r₀,hC,hRadius,hBound⟩ := other_end_actual_forward_arrival_level_uniform_projected_area
    (H:=H.horizonTimeReverse) B proj hProj (H.otherEndActualReversePoint x₀) origin hOrigin hR' hs a₀
  refine ⟨C,r₀,hC,hRadius,fun r hr t => ?_⟩
  refine (measure_mono (image_mono ?_)).trans (hBound r hr t)
  rintro x ⟨hx,p,hp,hReg,hTime⟩
  refine ⟨hx,H.otherEndActualReversePoint p,hp,
    (H.other_end_actual_original_DOC_ray_region_is_same_for_both_directions R p).mpr hReg,?_⟩
  rw [H.other_end_backward_arrival_is_true_reverse_forward _ p,
    H.other_end_actual_original_sphere_is_same_under_time_reversal hR] at hTime
  exact hTime

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_backward_arrival_level_uniform_projected_area






