import C30RSeatSpin.OriginalPhysicalTheCompactWholeAngularFamilyRetainsOneUniformTwoSidedNativeMoveWidthAndItsExactOppositeDirection
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Select only finitely many of the original chart sources. The
partition uses their actual open sets, its closed supports stay in the
selected original rooms, and its sum equals one at every physical
angle. In a finite angular point writer this ensures that the sum of
the supported old tangent velocities is exactly the single original
velocity, not a correction depending on a new chart. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem the_same_compact_original_smooth_angular_atlas_has_finitely_many_native_rooms_with_their_own_closed_supports_and_exact_smooth_weights
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ChartedSpace OriginalNativeAnglePlane X] [IsManifold 𝓘(ℝ,OriginalNativeAnglePlane) ∞ X] :
    ∃ J : Finset X,
      ∃ f : SmoothPartitionOfUnity ↥J (𝓘(ℝ,OriginalNativeAnglePlane)) X univ,
        (∀ j : ↥J,tsupport (f j)⊆(chartAt OriginalNativeAnglePlane j.val).source) ∧
        (∀ x,∑ j : ↥J,f j x=1) ∧
        ∀ x,∃ j : ↥J,0<f j x ∧ x∈(chartAt OriginalNativeAnglePlane j.val).source := by
  classical
  let U (x : X) := (chartAt OriginalNativeAnglePlane x).source
  have hU (x : X) : IsOpen (U x) := (chartAt OriginalNativeAnglePlane x).open_source
  have all : (univ:Set X)⊆⋃x,U x := fun x _=>mem_iUnion.mpr ⟨x,mem_chart_source _ x⟩
  obtain ⟨J,cover⟩ := (isCompact_univ : IsCompact (univ:Set X)).elim_finite_subcover U hU all
  have inJ : (univ:Set X)⊆⋃j : ↥J,U j.val := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (cover hx)
    obtain ⟨jJ,hu⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨⟨j,jJ⟩,hu⟩
  obtain ⟨f,sub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate (I:=𝓘(ℝ,OriginalNativeAnglePlane)) isClosed_univ
      (fun j : ↥J=>U j.val) (fun j=>hU j.val) inJ
  refine ⟨J,f,sub,?_ ,?_⟩
  · intro x
    simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one (mem_univ x)
  · intro x
    obtain ⟨j,hj⟩ := f.exists_pos_of_mem (mem_univ x)
    exact ⟨j,hj,sub j (subset_tsupport _ hj.ne')⟩

#print axioms the_same_compact_original_smooth_angular_atlas_has_finitely_many_native_rooms_with_their_own_closed_supports_and_exact_smooth_weights
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
