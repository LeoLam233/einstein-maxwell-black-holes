import TOD6_ACTUAL_VISIBLE_HORIZON_BOUNDED_GRAPH
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def originalActualAffineChartToAmbient (p : M) (A : Y ≃L[ℝ] SpaceTimeModel) :
    OpenPartialHomeomorph Y M :=
  let z := extChartAt STModel p p
  let S : Homeomorph SpaceTimeModel SpaceTimeModel :=
    { toFun := fun x => z+x
      invFun := fun x => x-z
      left_inv := by intro x; dsimp; abel
      right_inv := by intro x; dsimp; abel
      continuous_toFun := continuous_const.add continuous_id
      continuous_invFun := continuous_id.sub continuous_const }
  ((A.toHomeomorph.trans S).toOpenPartialHomeomorph).trans (chartAt SpaceTimeModel p).symm

theorem original_actual_affine_chart_to_ambient_exact (p : M) (A : Y ≃L[ℝ] SpaceTimeModel) (w : Y) :
    originalActualAffineChartToAmbient p A w =
      (extChartAt STModel p).symm (extChartAt STModel p p+A w) := rfl

theorem original_actual_affine_chart_to_ambient_zero (p : M) (A : Y ≃L[ℝ] SpaceTimeModel) :
    0 ∈ (originalActualAffineChartToAmbient p A).source ∧ originalActualAffineChartToAmbient p A 0 = p := by
  have hz : extChartAt STModel p p ∈ (chartAt SpaceTimeModel p).target :=
    (chartAt SpaceTimeModel p).map_source (mem_chart_source SpaceTimeModel p)
  constructor
  · change (0:Y) ∈ Set.univ ∧ extChartAt STModel p p+A 0 ∈ (chartAt SpaceTimeModel p).target
    exact ⟨mem_univ _,by rwa [map_zero,add_zero]⟩
  · rw [original_actual_affine_chart_to_ambient_exact,map_zero,add_zero]
    exact (extChartAt STModel p).left_inv (mem_extChartAt_source p)

end
end EMClassification
#print axioms EMClassification.original_actual_affine_chart_to_ambient_exact
#print axioms EMClassification.original_actual_affine_chart_to_ambient_zero