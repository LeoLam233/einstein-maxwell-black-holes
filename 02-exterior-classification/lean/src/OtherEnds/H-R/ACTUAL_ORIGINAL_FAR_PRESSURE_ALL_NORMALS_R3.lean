import TOD6_OTHER_END_ACTUAL_SIDE_UNIT_NORMALS_ALL_INTRINSIC_PAIRING_R4
import TOD6_OTHER_END_ACTUAL_FAR_BOUNDARY_INTRINSIC_PRESSURE_EXISTS_UNIQUE_R2
import TOD6_OTHER_END_ACTUAL_NATIVE_JOINT_NORMAL_PRICE_INPUTS_R2
import TOD6_OTHER_END_ACTUAL_LABELS_SAME_MARKED_COORDINATES_CONTINUOUS_R2
open Set Filter Function
open scoped Topology Manifold Matrix
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- On a complete marked far boundary, the written inner pressure is
one actual function on the original labels. Its value pairs with every
true unit conormal on that label, and the true metric has one operator
price for all those conormals. Continuity is supplied later by the
same local root rooms, not used here to select the value. -/
theorem OriginalKIDEndContext.other_end_actual_original_far_boundary_pressure_and_all_unit_normals
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (s : ℝ) (hS : s=1 ∨ s= -1) (dual : Bool) :
    ∃ R ≥ Q.selectedEnd.R₀, ∃ C > 0,
      let X := OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)
      let T := {l : X | l.point ∉ Q.raw.outside ∧
        ∃ x : SpaceModel, R < ‖x‖ ∧ l.point = Q.selectedEnd.ι x}
      let I := fun y => (Q.endMetric y)⁻¹
      let U := Q.otherEndNativeRealRaisedField s dual
      ∃ G : X → SpaceModel, ∃ p : X → ℝ, ContinuousOn G T ∧
      ∀ l ∈ T, l.point = Q.selectedEnd.ι (G l) ∧ R < ‖G l‖ ∧
        (∃ e, OtherEndWrittenInwardPressureAt Q.selectedEnd.ι (G l) e l.germ I U (p l)) ∧
        let N := {v | OtherEndExactWrittenSideUnitNormalAt
          Q.selectedEnd.ι (G l) l.germ (Q.endMetric (G l)) v}
        N.Nonempty ∧ ∀ v ∈ N, endMatrixPair (Q.endMetric (G l)) v v = 1 ∧
          p l = endMatrixPair (Q.endMetric (G l)) (U (G l)) v ∧
          ∀ w, |endMatrixPair (Q.endMetric (G l)) w v| ≤ C*‖w‖ := by
  classical
  obtain ⟨R₁,hR₁,hP⟩ := Q.other_end_actual_far_boundary_intrinsic_pressure_exists_unique s hS
  obtain ⟨R₂,_,_,_,hD⟩ := Q.other_end_actual_same_original_cut_joint_normal_price_inputs
  obtain ⟨R₃,_,hM⟩ := Q.other_end_actual_native_block_symm_inv_and_metric_read
  obtain ⟨R₄,_,C,hC,hOp⟩ := Q.raw.other_end_actual_remote_cut_unit_pair_op_bound Q.selectedEnd
  let R := max (max R₁ R₂) (max R₃ R₄)
  have hR : Q.selectedEnd.R₀ ≤ R := hR₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨R,hR,C,hC,?_⟩
  intro X T I U
  obtain ⟨G,hG,hRead⟩ := Q.raw.other_end_actual_labels_have_continuous_same_marked_coordinates
    Q.selectedEnd T (by
      intro l hl
      obtain ⟨x,hx,he⟩ := hl.2
      exact ⟨x,hR.trans_lt hx,he⟩)
  have hX (l : X) (hl : l ∈ T) : R < ‖G l‖ := by
    obtain ⟨x,hx,he⟩ := hl.2
    have hEq : G l = x := congrArg Subtype.val (Q.selectedEnd.embedded.injective
      (a₁:=⟨G l,(hRead l hl).1⟩) (a₂:=⟨x,hR.trans_lt hx⟩) ((hRead l hl).2.symm.trans he))
    simpa only [hEq] using hx
  have hFirst (l : X) (hl : l ∈ T) :
      ∃ p, ∃ e, OtherEndWrittenInwardPressureAt Q.selectedEnd.ι (G l) e l.germ I U p :=
    (hP (G l) (((le_max_left R₁ R₂).trans (le_max_left _ _)).trans_lt (hX l hl))
      l (hRead l hl).2 hl.1 dual).exists
  let P (l : X) : ℝ := if hl : l ∈ T then (hFirst l hl).choose else 0
  refine ⟨G,P,hG,?_⟩
  intro l hl
  have hPP : ∃ e, OtherEndWrittenInwardPressureAt Q.selectedEnd.ι (G l) e l.germ I U (P l) := by
    simpa only [P,dite_eq_left hl] using (hFirst l hl).choose_spec
  refine ⟨(hRead l hl).2,hX l hl,hPP,?_⟩
  obtain ⟨e,hE⟩ := hPP
  let x := G l
  have hx₂ : R₂ < ‖x‖ := ((le_max_right R₁ R₂).trans (le_max_left _ _)).trans_lt (hX l hl)
  have hx₃ : R₃ < ‖x‖ := ((le_max_left R₃ R₄).trans (le_max_right _ _)).trans_lt (hX l hl)
  have hx₄ : R₄ < ‖x‖ := ((le_max_right R₃ R₄).trans (le_max_right _ _)).trans_lt (hX l hl)
  obtain ⟨hDet,hFloor,_,_⟩ := hD x hx₂
  obtain ⟨_,_,_,hPhys⟩ := hM x hx₃
  have hj : ContinuousAt Q.selectedEnd.ι x :=
    (Q.selectedEnd.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds (hRead l hl).1)).continuousAt
  obtain ⟨hN,hPairs⟩ := other_end_actual_intrinsic_pressure_equals_all_own_unit_normal_pairings
    Q.selectedEnd.ι x e l.germ (Q.endMetric x) I U (P l) hj hDet rfl
    (fun v hv => (show (0:ℝ) < (1/2)*‖v‖^2 by positivity).trans_le (hFloor v)) hE
  refine ⟨hN,?_⟩
  intro v hv
  obtain ⟨hun,hF⟩ := hPairs v hv
  refine ⟨hun,hF,fun w => ?_⟩
  have hW := hOp x hx₄ v w ((hPhys v v).symm.trans hun)
  change |endMatrixPair (Q.endMetric x) w v| ≤ C*‖w‖
  rw [hPhys w v]
  exact hW

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_original_far_boundary_pressure_and_all_unit_normals
