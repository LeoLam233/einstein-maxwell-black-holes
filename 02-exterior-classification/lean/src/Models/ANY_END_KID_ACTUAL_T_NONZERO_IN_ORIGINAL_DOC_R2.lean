import DOC_ACTUAL_ORBIT_PROJECTION_KERNEL_R2

/-! The original stationary vector never vanishes in its own DOC.
The true smooth orbit projection has three-dimensional range and
kernel exactly the line of the same original T; there is no reliance
on a timelike choice there. -/
namespace EMClassification
open Set Function
open scoped Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.actual_original_T_ne_zero_at_own_DOC
    (H:ClassificationInput (M:=M) (S:=S)) (p:H.outside) : H.T p.val≠0 := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  obtain ⟨ψ,_,_,K⟩:=H.actualAmbientOrbitRead_kernel p
  let L : SpaceTimeModel→L[ℝ]SpaceModel := mfderiv STModel CutModel ψ p.val
  intro X
  have ker (u:SpaceTimeModel) (U:L u=0) : u=0 := by
    obtain ⟨s,e⟩:=(K u).1 U
    rw [X,smul_zero] at e
    exact e
  have inj : Injective L := by
    intro u v h
    apply sub_eq_zero.mp
    apply ker
    rw [map_sub,h,sub_self]
  have dim := LinearMap.finrank_le_finrank_of_injective (f:=L.toLinearMap) inj
  rw [finrank_euclideanSpace_fin,finrank_euclideanSpace_fin] at dim
  omega

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_original_T_ne_zero_at_own_DOC
