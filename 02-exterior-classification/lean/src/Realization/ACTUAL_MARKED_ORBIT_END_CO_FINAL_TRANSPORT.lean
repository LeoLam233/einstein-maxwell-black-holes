import TOD2_REALIZATION_ACTUAL_TOPOLOGICAL_ENDS_NATIVE_HOMEOMORPH_R2
import TOD2_REALIZATION_ACTUAL_MP_OUTER_END_LITERAL_SIDES_AND_INNER_LABELS

/-! Transport the chosen physical tail and all its cofinal sides
through the literal actual orbit homeomorphism, keeping its mark. -/
namespace EMClassification.ConverseGlue
open Set Function
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {M B:Type*} [TopologicalSpace M] [TopologicalSpace B]

theorem actual_native_orbit_end_same_far_map_is_distinguished
    (φ:StationaryFlow M) (D:Set M) (F:OrbitSpace φ D≃ₜB)
    (endMap:SpaceModel→M) (e:TopologicalEnd B)
    (H:∀K:{A:Set B // IsCompact A},∃R:ℝ,∀x:SpaceModel,R<‖x‖ →
      ∃hx:endMap x∈D,F (Quotient.mk (orbitSetoid φ D) ⟨endMap x,hx⟩)∈e.side K) :
    IsDistinguishedOrbitEnd φ D endMap (actualOriginalEndUnderNativeHomeo F.symm e) := by
  intro K
  obtain ⟨R,KR⟩:=H (actualEndHomeoPullCompact F.symm K)
  exact ⟨R,fun x X=>KR x X⟩

theorem actual_native_orbit_inner_ends_are_original_nonouter_labels
    {I:Type*} (φ:StationaryFlow M) (D:Set M) (F:OrbitSpace φ D≃ₜB)
    (e:Option I≃TopologicalEnd B) :
    Nonempty (I≃InnerEnds φ D (actualOriginalEndUnderNativeHomeo F.symm (e none))) := by
  let G:=e.trans (actualOriginalTopologicalEndsEquivOfNativeHomeo F.symm)
  exact ⟨actualEndOtherLabelsEquivFromChosenOuter G⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_native_orbit_end_same_far_map_is_distinguished
#print axioms EMClassification.ConverseGlue.actual_native_orbit_inner_ends_are_original_nonouter_labels
