import TOD6_HORIZON_ACTUAL_NORMAL_AC_TRACE
import TOD2_REALIZATION_ACTUAL_NORMAL_PHYSICAL_CAUSAL_LOCAL_CLOSED_R4

open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- A genuine a.e.-causal chart limit in the open original DOC gives two
points in its original causal relation, via the true normal geodesic in
that same local room. This does not require that the limiting arc itself
be smooth or lie on a horizon. -/
theorem actualS1_rough_native_normal_room_gives_actual_causal_relation
    (g : MetricField M) (V : (x : M)→TVec x) (p : M)
    {D : Set M} {O : Set SpaceTimeModel}
    (ho : O⊆(extChartAt STModel p).target) (hD : ∀ x∈O,(extChartAt STModel p).symm x∈D)
    {z : SpaceTimeModel} {A : ActualChartIVP (coordTensor g p) O z}
    (B : ActualNormalBox A) (C : ChartCone (coordTensor g p) O (writtenTime V p))
    (b : ℝ→SpaceTimeModel) (a d : ℝ) (ad : a≤d)
    (T : ChartLipschitzCausalTrace (coordTensor g p) (writtenTime V p) z B.r b a d) :
    let x := b a
    let y := b d
    let xa : x∈ball z B.r := T.maps (left_mem_Icc.mpr ad)
    let ya : y∈ball z B.r := T.maps (right_mem_Icc.mpr ad)
    CausalIn g V D ⟨(extChartAt STModel p).symm x,hD x (B.point_mem xa)⟩
      ⟨(extChartAt STModel p).symm y,hD y (B.point_mem ya)⟩ := by
  intro x y hx hy
  by_cases E : x=y
  · have R : (⟨(extChartAt STModel p).symm x,hD x (B.point_mem hx)⟩ : D)=
      ⟨(extChartAt STModel p).symm y,hD y (B.point_mem hy)⟩ :=
      Subtype.ext (congrArg (extChartAt STModel p).symm E)
    rw [←R]
    exact Relation.ReflTransGen.refl
  · have v := B.ac_trace_log_causal C T (right_mem_Icc.mpr ad) E
    exact Relation.ReflTransGen.single (actualNormal_log_causal_outside_word g V p ho hD B C hx hy v)

end
end EMClassification
#print axioms EMClassification.actualS1_rough_native_normal_room_gives_actual_causal_relation
