import TOD6_ACTUAL_STATIONARY_EXP

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
open GeodesicPath
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Original exponential equivariance read in the same real
chart on both ends. A common open parameter box gives an
eventual equality of germs, so the germ can be differentiated. -/
theorem actual_exp_written_equivariance_germ (p : M) (t : ℝ)
    {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (hO : O ⊆ (extChartAt STModel p).target)
    {X : Type*} [TopologicalSpace X] {x : X}
    (u v : X → GeodesicState)
    (hPair : ∀ᶠ y in 𝓝 x, u y ∈ A.domain ∧ v y ∈ A.domain ∧
      phaseOut p (v y) = H.stationaryPhase t (phaseOut p (u y))) :
    (fun y => A.exp (v y)) =ᶠ[𝓝 x] H.stationWrite t p p ∘ (fun y => A.exp (u y)) := by
  filter_upwards [hPair] with y hy
  let e := extChartAt STModel p
  have hv : A.exp (v y) ∈ O := by
    rw [← A.unitArc_one hy.2.1]
    exact (A.unitArc_true hy.2.1 1 ⟨by norm_num,le_rfl⟩).1
  have hEq := H.actualChartIVP_stationary_exp t p p A A hO hO hy.1 hy.2.1 hy.2.2
  have hh := congrArg e hEq
  rw [e.right_inv (hO hv)] at hh
  exact hh.symm

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_exp_written_equivariance_germ

