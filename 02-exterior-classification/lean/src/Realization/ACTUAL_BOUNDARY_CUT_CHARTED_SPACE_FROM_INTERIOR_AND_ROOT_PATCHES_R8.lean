import TOD2_REALIZATION_ACTUAL_CUT_CHARTED_SPACE_FROM_ORIGINAL_LOCAL_COVER_R5
import TOD2_REALIZATION_ACTUAL_CUT_INTERIOR_HALFSPACE_OPEN_EMBEDDING_R4
import TOD2_REALIZATION_ACTUAL_CUT_CLOSED_RADIAL_GRAPH_LOCAL_OPEN_EMBEDDING_R4
import TOD2_REALIZATION_KN_ACTUAL_UNIT_SPHERE_MANIFOLD_R2

/-! Actual charts on a literal cut closure. Interior open points
use their real open Euclidean labels; a root patch uses the same
closed radial variable paired with its physical angular chart. -/
namespace EMClassification.ConverseGlue
open Set Function Topology TopologicalSpace KNConverse
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1170000
variable {X:Type*} [TopologicalSpace X]

theorem original_cut_relative_interior_and_root_cover_has_halfspace_atlas
    (U:Opens SpaceModel) (j:U→X) (J:IsOpenEmbedding j)
    {I:Type*} (W:I→ℝ) (p:∀i,originalBoundedClosedRadialRoom (W i)×KNUnitDirection→X)
    (P:∀i,IsOpenEmbedding (p i))
    (C:∀x:X,(∃y:U,j y=x)∨∃i y,p i y=x) :
    Nonempty (ChartedSpace (EuclideanHalfSpace 3) X) := by
  apply original_actual_charted_space_from_a_chart_in_each_real_point
  intro x
  rcases C x with ⟨y,rfl⟩|⟨i,y,rfl⟩
  · let _ : Nonempty U:=⟨y⟩
    let e:OpenPartialHomeomorph X SpaceModel:=installedOpenChart (E:=SpaceModel) j J y
    let F:=originalInteriorEuclideanToClosedHalfspace
    let E:=original_interior_Euclidean_is_open_embedding_into_same_halfspace
    let k:=E.toOpenPartialHomeomorph F
    have h : j y∈e.source := by
      change j y∈((J.toOpenPartialHomeomorph j).symm.trans (chartAt SpaceModel y)).source
      refine ⟨?_,?_⟩
      · rw [OpenPartialHomeomorph.symm_symm]
        exact (J.toOpenPartialHomeomorph j).map_source (mem_univ y)
      · change (J.toOpenPartialHomeomorph j).symm (j y)∈(chartAt SpaceModel y).source
        have R:(J.toOpenPartialHomeomorph j).symm (j y)=y:=(J.toOpenPartialHomeomorph j).left_inv (mem_univ y)
        rw [R]
        exact mem_chart_source SpaceModel y
    exact ⟨e.trans k,⟨h,mem_univ _⟩⟩
  · let R:=originalBoundedClosedRadialRoom (W i)
    let h : IsOpenEmbedding (Subtype.val:R→Ici (0:ℝ)):=R.isOpen.isOpenEmbedding_subtypeVal
    let _ : Nonempty R:=⟨y.1⟩
    let a:=h.toOpenPartialHomeomorph (Subtype.val:R→Ici (0:ℝ))
    let _ : ChartedSpace (ℝ×ℝ) KNUnitDirection:=knOriginalUnitSphereChartedSpace
    let b:=chartAt (ℝ×ℝ) y.2
    let K:=a.prod b
    have K₀ : y∈K.source:=⟨mem_univ _,mem_chart_source _ _⟩
    let _ : Nonempty (R×KNUnitDirection):=⟨y⟩
    let d:=(P i).toOpenPartialHomeomorph (p i)
    have DY : p i y∈d.symm.source:=by
      change p i y∈d.symm.symm.target
      rw [OpenPartialHomeomorph.symm_symm]
      exact d.map_source (mem_univ y)
    have D₀ : d.symm (p i y)=y:=d.left_inv (mem_univ y)
    let w:=d.symm.trans K
    have L : p i y∈w.source:=by
      refine ⟨DY,?_⟩
      change d.symm (p i y)∈K.source
      rw [D₀]
      exact K₀
    exact ⟨w.trans actualCutHalfspaceProductHomeomorph.toOpenPartialHomeomorph,⟨L,mem_univ _⟩⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_cut_relative_interior_and_root_cover_has_halfspace_atlas
