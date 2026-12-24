import TOD6_HORIZON_ACTUAL_COFINAL_FLOW_NULL_AT_ZERO_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S A : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The same actual flow law moves the normalized physical jet at
time zero to any positive or negative time on that orbit. -/
theorem ClassificationInput.original_horizon_phase_flow_null_all_times
    (H : ClassificationInput (M:=M) (S:=S))
    (O : (x : M) → TVec x) (φ : StationaryFlow A) (P : A → M × SpaceTimeModel)
    (h0 : ∀ x, H.OriginalNormalizedNullAt O (fun s => P (φ.eval s x)) 0) :
    ∀ x t, H.OriginalNormalizedNullAt O (fun s => P (φ.eval s x)) t := by
  intro x t
  let d := fun r : ℝ => P (φ.eval r (φ.eval t x))
  let a := fun s : ℝ => s-t
  have ha : HasDerivAt a 1 t := (hasDerivAt_id t).sub_const t
  have hAt : a t = 0 := sub_self t
  have he : (fun s => P (φ.eval s x)) = d ∘ a := by
    funext s
    change P (φ.eval s x) = P (φ.eval (s-t) (φ.eval t x))
    rw [← φ.add,sub_add_cancel]
  have hd := h0 (φ.eval t x)
  have hd' : H.OriginalNormalizedNullAt O d (a t) := hAt.symm ▸ hd
  rw [he]
  refine ⟨?_,?_⟩
  · simpa only [Function.comp_assoc] using hd'.1.comp ha.continuousAt
  · intro p hp
    have hJ := (hd'.2 p hp).scomp t ha
    simpa only [one_smul,Function.comp_def] using hJ

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_horizon_phase_flow_null_all_times
