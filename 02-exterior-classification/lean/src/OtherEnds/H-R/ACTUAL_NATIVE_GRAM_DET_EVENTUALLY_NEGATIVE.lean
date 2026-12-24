import TOD6_OTHER_END_ACTUAL_NATIVE_RAISED_TIME_ROW_C1_FAR_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Genuine Lorentz determinant on the same fixed end metric matrix. -/
theorem OriginalKIDEndContext.other_end_actual_same_native_gram_determinant_eventually_negative
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R : ℝ, ∀ x : SpaceModel, R < ‖x‖ → (Q.actualOtherEndNativeFrameMetric x).det < 0 := by
  let L := comap (fun y : SpaceModel => ‖y‖) atTop
  let G : SpaceModel → OtherEndNativeArray := fun x => Q.actualOtherEndNativeFrameMetric x
  let G₀ : OtherEndNativeArray := Tod4.ηLorentzFour
  have hRad : Tendsto (fun y : SpaceModel => ‖y‖) L atTop := tendsto_comap
  have hL : Tendsto G L (𝓝 G₀) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr
      ((Q.actual_other_end_both_native_metric_limits_on_filter L id hRad).1 i))
  let O : Set OtherEndNativeArray := {g | (Matrix.of g : Tod4.FourMatrix).det < 0}
  have hO : IsOpen O := by
    apply isOpen_lt _ continuous_const
    change Continuous (fun q : OtherEndNativeArray => (Matrix.of q : Tod4.FourMatrix).det)
    simp only [Matrix.det_apply']
    fun_prop
  have h0 : G₀ ∈ O := by
    change Tod4.ηLorentzFour.det < 0
    rw [Tod4.ηLorentzFour_det]
    norm_num
  have hN : ∀ᶠ y in L, G y ∈ O := hL (hO.mem_nhds h0)
  rw [Filter.eventually_comap] at hN
  obtain ⟨R,hR⟩ := eventually_atTop.mp hN
  exact ⟨R,fun x hx => hR ‖x‖ hx.le x rfl⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_same_native_gram_determinant_eventually_negative