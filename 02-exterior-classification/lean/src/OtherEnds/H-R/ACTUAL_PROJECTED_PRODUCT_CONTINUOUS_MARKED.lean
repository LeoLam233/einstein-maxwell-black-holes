import TOD6_OTHER_END_ACTUAL_PROJECTED_CUT_PRODUCT_AMBIENT_EXACT_R2
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- On every subset within the genuine marked domain, the written
affine product is a continuous map to the same actual physical cut. -/
theorem ClassificationInput.other_end_actual_native_projected_product_continuous_on_marked_room
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x : SpaceModel) (B : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel) (Ω : Set (LabelPlane × ℝ))
    (hTail : ∀ w ∈ Ω, E.R₀ < ‖x+B w‖) :
    ContinuousOn (fun w => E.ι (x+B w)) Ω := by
  have hW : ContinuousOn (fun w : LabelPlane × ℝ => x+B w) Ω :=
    (continuous_const.add B.continuous).continuousOn
  have hE := E.smooth.continuousOn
  exact hE.comp hW (fun _ hw => hTail _ hw)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_projected_product_continuous_on_marked_room
