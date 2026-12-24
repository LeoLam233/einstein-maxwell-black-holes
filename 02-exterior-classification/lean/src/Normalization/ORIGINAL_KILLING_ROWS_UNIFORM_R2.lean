import TOD2_NORM_ORIGINAL_KID_COMMON_ACTUAL_LIMIT_R13

/-! Original actual unrescaled Killing bound for the Maxwell
potential normalization. This is available before the further
exclusion of a null limiting translation. -/
namespace EMClassification
open Set Filter
open scoped ContDiff Manifold Topology
noncomputable section
set_option maxRecDepth 4100
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_original_Killing_component_uniform_bound
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃R>max H.R 1,∃C>0,∀x:SpaceModel,R<‖x‖→∀i:Ix4,|H.normOriginalGlobalKillingRows x i|≤C := by
  obtain ⟨R,r,C,c,_p,_p0,_lim,_limL,P⟩ := H.norm_original_actual_Killing_common_nonzero_limit
  refine ⟨R,r,C,c,fun x hx i=>?_⟩
  have h := (P x hx.le).1
  change ‖H.normOriginalKIDValueVec x‖≤C at h
  have q := (pi_norm_le_iff_of_nonneg c.le).1 h i
  simpa only [Real.norm_eq_abs,ClassificationInput.normOriginalKIDValueVec] using q

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_original_Killing_component_uniform_bound

