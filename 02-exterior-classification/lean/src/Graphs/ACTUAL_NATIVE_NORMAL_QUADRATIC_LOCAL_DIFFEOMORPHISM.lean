import TOD4_HORIZONTAL_ACTUAL_QUADRATIC_NORMAL_CHART_R5
import DOC_ACTUAL_CUT_WRITTEN_LOCAL_INVERSE

/-! The actual quadratic normalization is a true local spatial
rechart with open source/target and smooth inverse. One may
shrink it to the receiving part of the original physical chart. -/
namespace EMClassification.Tod4
open Set Filter Function Metric
open scoped Topology ContDiff
noncomputable section

theorem actualGraph_actual_quadratic_normal_map_smooth
    (x : SpaceModel) (J : SpaceModel≃L[ℝ]SpaceModel) (Γ : HorizontalSpatialConnection) :
    ContDiff ℝ ∞ (actualHorizontalNormalCoordinate x J Γ) := by
  let j : SpaceModel→SpaceModel := J
  have Jc : ContDiff ℝ ∞ j := J.toContinuousLinearMap.contDiff
  have Gc : ContDiff ℝ ∞ (fun y=>Γ (j y)) := Γ.contDiff.comp Jc
  have C : ContDiff ℝ ∞ (fun y=>Γ (j y) (j y)) := Gc.clm_apply Jc
  change ContDiff ℝ ∞ (fun y=>x+j y-(1/2:ℝ) • Γ (j y) (j y))
  exact (contDiff_const.add Jc).sub (C.const_smul _)

theorem actualGraph_actual_quadratic_normal_map_has_smooth_local_inverse
    (x : SpaceModel) (J : SpaceModel≃L[ℝ]SpaceModel) (Γ : HorizontalSpatialConnection)
    (S : ∀ u v,Γ u v=Γ v u) :
    let F := actualHorizontalNormalCoordinate x J Γ
    ∃ I : OpenPartialHomeomorph SpaceModel SpaceModel,0∈I.source ∧ x∈I.target ∧
      (∀ y,I y=F y) ∧ F 0=x ∧ fderiv ℝ F 0=J.toContinuousLinearMap ∧
      ContDiffAt ℝ ∞ I.symm x := by
  intro F
  have F₀ : F 0=x := actualHorizontal_normal_coordinate_value_zero x J Γ
  have J₀ : fderiv ℝ F 0=J.toContinuousLinearMap := by
    ext v
    rw [actualHorizontal_normal_coordinate_first x J Γ S]
    simp
  have C : ContDiffAt ℝ ∞ F 0 := (actualGraph_actual_quadratic_normal_map_smooth x J Γ).contDiffAt
  have D : HasFDerivAt F J.toContinuousLinearMap 0 :=
    J₀ ▸ (C.differentiableAt (by simp)).hasFDerivAt
  let I := C.toOpenPartialHomeomorph F D (by simp)
  exact ⟨I,C.mem_toOpenPartialHomeomorph_source D (by simp),
    F₀ ▸ C.image_mem_toOpenPartialHomeomorph_target D (by simp),
    fun _=>rfl,F₀,J₀,F₀ ▸ C.to_localInverse D (by simp)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_actual_quadratic_normal_map_smooth
#print axioms EMClassification.Tod4.actualGraph_actual_quadratic_normal_map_has_smooth_local_inverse