import TOD4_GRAPH_FACE_ACTUAL_NULL_WEDGE_SMOOTH_FROM_RETURN_R7
import TOD4_GRAPH_FACE_ACTUAL_REAL_CORNER_MATRIX_GERM_R3

/-! Shrink an actual physical normal chart symmetrically about
its bifurcation axis, and extend exactly the metric of that
chart. No reflection invariance of the original chart image is
required a priori. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace Matrix
open scoped Topology ContDiff BigOperators Manifold
noncomputable section

theorem actualFaceReflectLinear_involutive : Involutive actualFaceReflectLinear := by
  intro z
  rw [actualFaceReflectLinear_reads_same,actualFaceReflectLinear_reads_same]
  exact actualGraphSpacetimeFaceReflect_involutive z

set_option maxHeartbeats 1400000 in
theorem actualFace_original_germ_has_symmetric_smooth_wedge_extension
    (G : Cov2) (O : Opens SpaceTimeModel) (p : SpaceTimeModel) (a : ℝ)
    (pO : p∈O) (axis : actualGraphNormalRadius p=0) (a₀ : 1<a)
    (GT : ∀ i j,ContDiffOn ℝ ∞ (fun x=>G x i j) O)
    (germ : ∀ q∈O,actualGraphNormalRadius q=0→∀ i j,
      (fun y=>G y i j)=ᶠ[𝓝 q]
        (fun y=>actualFaceBoostScalar a i*actualFaceBoostScalar a j*G (actualFaceWritingBoost a y) i j)) :
    ∃ R>0,closedBall p R⊆O ∧
      (∀ i j,ContDiffOn ℝ ∞ (fun x=>actualFaceNullBlendedMetric G x i j) (ball p R)) ∧
      actualGraphFaceMetricPull (actualFaceNullBlendedMetric G)=actualFaceNullBlendedMetric G ∧
      (∀ x∈closedBall p R,0≤x 0→0≤x 1→actualFaceNullBlendedMetric G x=G x) := by
  let U := O ⊓ (⟨actualFaceReflectLinear ⁻¹' O,O.isOpen.preimage actualFaceReflectLinear.continuous⟩ :
    Opens SpaceTimeModel)
  have pU : p∈U := ⟨pO,by change actualFaceReflectLinear p∈O; rwa [actualFaceReflectLinear_fixes_axis p axis]⟩
  have JO : MapsTo actualFaceReflectLinear U U := by
    intro x hx
    refine ⟨hx.2,?_⟩
    change actualFaceReflectLinear (actualFaceReflectLinear x)∈O
    rw [actualFaceReflectLinear_involutive]
    exact hx.1
  obtain ⟨r,r₀,rb⟩ := Metric.isOpen_iff.mp U.isOpen p pU
  let R := r/2
  have R₀ : 0<R := half_pos r₀
  have B : closedBall p R⊆U := (closedBall_subset_ball (half_lt_self r₀)).trans rb
  have BO : closedBall p R⊆O := fun x hx=>(B hx).1
  refine ⟨R,R₀,BO,?_⟩
  exact actualFace_same_null_wedge_smooth_reflection_from_return G U p R a axis B
    (fun i j=>(GT i j).mono (fun _ hy=>hy.1)) JO a₀ (actualFaceWritingBoost a)
    (actualFaceWritingBoost_axes a) (fun x _ hx=>actualFaceWritingBoost_fixes_axis a x hx)
    (fun x hx x₀=>germ x (BO hx) x₀)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFace_original_germ_has_symmetric_smooth_wedge_extension
