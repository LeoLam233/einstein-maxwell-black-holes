import TOD6_HORIZON_GENERATOR_ACTUAL_PIECEWISE_STRICT_PATH_JOIN_R2
import RAY_ACTUAL_SPHERE_BOUNDARY

open Set Function
open scoped Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Choose the original far line before the tube widths. Every
actual positive launch then communicates to that same line by a
piecewise strict path in D∞. The chosen endpoint is separated
by the exact original stationary norm, not a chart cutoff. -/
theorem horizon_finite_branch_original_strict_escape_path
    (x : SpaceModel) (hx : H.R < ‖x‖) :
    let L := fun t => H.flow.eval t (H.selectedEnd.ι x)
    ∃ χ > (0:ℝ), (∀ t, H.g (L t) (H.T (L t)) (H.T (L t)) = -χ) ∧
      ∀ p : H.outside, ∃ q : H.outside, ∃ t : ℝ, q.val = L t ∧
        Nonempty (H.OriginalPiecewiseStrictPath p q) := by
  dsimp only
  obtain ⟨χ,hχ,hL,hCom⟩ := H.horizon_actual_fixed_line_barrier_and_communication x hx
  refine ⟨χ,hχ,hL,?_⟩
  intro p
  obtain ⟨t,ht⟩ := (hCom p.val p.property).2
  let q : H.outside := ⟨H.flow.eval t (H.selectedEnd.ι x),
    H.saturation_inside ⟨t,H.selectedEnd.ι x,⟨x,hx,rfl⟩,rfl⟩⟩
  exact ⟨q,t,rfl,OriginalPiecewiseStrictPath.of_chain
    (H.horizon_original_chronological_strict_chain p.property q.property ht)⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.horizon_finite_branch_original_strict_escape_path