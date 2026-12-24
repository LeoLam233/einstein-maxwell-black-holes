import TOD6_OTHER_END_ACTUAL_MARKED_ROOM_EXACT_ON_ORIGINAL_CUT
import TOD6_OTHER_END_ACTUAL_UNIFORM_CAP_SAME_TWO_SIGNED_ROOT_ROOM_R3_WITH_JETS
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- A product slab for one marked cut is open in the actual cut and
has an exact ambient open representative. The spatial inverse reads
the same labels; the ambient slab need not itself be a product. -/
theorem other_end_actual_same_projected_cut_product_has_ambient_open_representative
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x : SpaceModel) (B : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel)
    (V : Set LabelPlane) (I : Set ℝ) (hV : IsOpen V) (hI : IsOpen I)
    (hFar : ∀ y ∈ V, ∀ t ∈ I, E.R₀ < ‖x+B (y,t)‖) :
    ∃ W : Set M, IsOpen W ∧
      range H.cut.inclusion ∩ W = (fun q : LabelPlane × ℝ => E.ι (x+B q)) '' (V ×ˢ I) ∧
      (∀ y ∈ V, ∀ t ∈ I, E.ι (x+B (y,t)) ∈ W) := by
  let Q (v : SpaceModel) := B.symm (v-x)
  let D := Q ⁻¹' (V ×ˢ I)
  have hDo : IsOpen D := (hV.prod hI).preimage (B.symm.continuous.comp (continuous_id.sub continuous_const))
  have hDA (v : SpaceModel) : x+B (Q v) = v := by
    rw [show B (Q v) = v-x from B.apply_symm_apply (v-x)]
    abel
  have hAD (q : LabelPlane × ℝ) : Q (x+B q) = q := by
    change B.symm (x+B q-x) = q
    rw [show x+B q-x = B q by abel,B.symm_apply_apply]
  have hTail : D ⊆ {v | E.R₀ < ‖v‖} := by
    intro v hv
    have h := hFar (Q v).1 hv.1 (Q v).2 hv.2
    change E.R₀ < ‖v‖
    simpa only [Prod.mk.eta,hDA] using h
  obtain ⟨W,hW,hEq⟩ := H.other_end_actual_marked_room_is_exact_on_original_cut E D hDo hTail
  have hIdent : E.ι '' D = (fun q : LabelPlane × ℝ => E.ι (x+B q)) '' (V ×ˢ I) := by
    ext p
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨Q v,hv,congrArg E.ι (hDA v)⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨x+B q,by change Q (x+B q) ∈ V ×ˢ I; rwa [hAD],rfl⟩
  rw [hIdent] at hEq
  exact ⟨W,hW,hEq,fun y hy t ht =>
    (show E.ι (x+B (y,t)) ∈ range H.cut.inclusion ∩ W by rw [hEq]; exact ⟨(y,t),⟨hy,ht⟩,rfl⟩).2⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_same_projected_cut_product_has_ambient_open_representative
