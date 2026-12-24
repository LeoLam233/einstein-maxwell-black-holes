import TOD6_OTHER_END_ACTUAL_ORIGINAL_CUT_COMPONENT_PREIMAGE_OPEN_R2
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A far frontier point for the actual chosen component cannot lie
in the original exterior itself. Relative closedness pays its
membership if it were in the DOC; the actual openness in Cartesian
coordinates then excludes its being a frontier point. -/
theorem ClassificationInput.other_end_actual_marked_frontier_is_not_inside_exterior
    (H : ClassificationInput (M:=M) (S:=S))
    (x₀ : H.outside) (hx₀ : x₀ ∈ H.cutInExterior)
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (q : SpaceModel) (hq : E.R₀ < ‖q‖)
    (hFront : q ∈ frontier {x : SpaceModel | E.R₀ < ‖x‖ ∧
      ∃ p ∈ H.cutComponent x₀, p.val = E.ι x}) :
    E.ι q ∉ H.outside := by
  intro hOut
  let Ω := {x : SpaceModel | E.R₀ < ‖x‖ ∧ ∃ p ∈ H.cutComponent x₀, p.val = E.ι x}
  let p : H.outside := ⟨E.ι q,hOut⟩
  have hMem : p ∈ H.cutComponent x₀ := by
    by_contra hNo
    have hOpen : IsOpen (H.cutComponent x₀)ᶜ :=
      (H.cutComponent_closed x₀ hx₀).isOpen_compl
    obtain ⟨V,hV,hEq⟩ := isOpen_induced_iff.mp hOpen
    have hpV : E.ι q ∈ V := by
      have hp : p ∈ (H.cutComponent x₀)ᶜ := hNo
      rw [← hEq] at hp
      exact hp
    have hAt : ContinuousAt E.ι q :=
      E.smooth.continuousOn.continuousAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hq)
    obtain ⟨u,huV,huΩ⟩ :=
      mem_closure_iff_nhds.mp hFront.1 (E.ι ⁻¹' V) (hAt.tendsto (hV.mem_nhds hpV))
    obtain ⟨_,z,hz,hzu⟩ := huΩ
    have hz' : z ∈ (H.cutComponent x₀)ᶜ := by
      rw [← hEq]
      change z.val ∈ V
      exact hzu ▸ huV
    exact hz' hz
  have hQo : q ∈ Ω := ⟨hq,p,hMem,rfl⟩
  have hopen := H.other_end_original_cut_component_preimage_is_open E x₀
  exact hFront.2 (hopen.interior_eq.symm ▸ hQo)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_marked_frontier_is_not_inside_exterior
