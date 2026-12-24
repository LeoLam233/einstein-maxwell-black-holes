import TOD4_S1_ACTUAL_WRITTEN_CUT_INVERSE_CONORMAL

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- At any point of the same physical room, the actual inverse chart
is smooth once the forward chart has its true invertible differential.
No second inverse chart is kept: equality follows on the germ. -/
theorem actualS1_existing_room_inverse_is_smooth_from_same_forward_jet
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (E : OpenPartialHomeomorph X Y) (x : X) (X₀ : x∈E.source)
    (S : ContDiffAt ℝ ∞ E x) (L : X≃L[ℝ]Y)
    (D : HasFDerivAt E L.toContinuousLinearMap x) :
    ContDiffAt ℝ ∞ E.symm (E x) := by
  let W := S.toOpenPartialHomeomorph E D (by simp)
  have xW : x∈W.source := S.mem_toOpenPartialHomeomorph_source D (by simp)
  have Ex : E x∈E.target := E.map_source X₀
  have ec : ContinuousAt E.symm (E x) :=
    E.continuousOn_symm.continuousAt (E.open_target.mem_nhds Ex)
  have ew : ∀ᶠ z in 𝓝 (E x),E.symm z∈W.source := by
    have C : W.source∈𝓝 (E.symm (E x)) := by
      rw [E.left_inv X₀]
      exact W.open_source.mem_nhds xW
    exact ec.tendsto.eventually C
  have H : E.symm=ᶠ[𝓝 (E x)] W.symm := by
    filter_upwards [ew,E.open_target.eventually_mem Ex] with z Z Q
    have P := W.left_inv Z
    change W.symm (E (E.symm z))=E.symm z at P
    rw [E.right_inv Q] at P
    exact P.symm
  exact (S.to_localInverse D (by simp)).congr_of_eventuallyEq H

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_existing_room_inverse_is_smooth_from_same_forward_jet
