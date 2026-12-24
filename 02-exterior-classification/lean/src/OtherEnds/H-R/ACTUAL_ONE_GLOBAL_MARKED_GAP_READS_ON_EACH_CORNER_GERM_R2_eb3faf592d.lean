import TOD6_OTHER_END_ACTUAL_INTRINSIC_GAP_AND_POSITION_ARE_SINGLE_FUNCTIONS_OF_THE_ORIGINAL_LABEL_R2
import TOD6_OTHER_END_ACTUAL_ORIGINAL_ANGLE_GERM_IS_AUTOMATIC_IN_THE_MARKED_ENDPOINT_NEIGHBORHOOD
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- The globally chosen measurable-free label readback Z is, as a germ on
the true labelled corner locus, given by the fixed pair of canonical smooth
normal fields. This handles simultaneous convergence of the point and label. -/
theorem OriginalKIDEndContext.other_end_actual_intrinsic_label_gap_has_its_fixed_native_formula_on_the_joint_marked_corner_germ
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ s : ℝ,
      ∃ Z : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside) → SpaceModel × SpaceModel,
        (∀ B : OtherEndOriginalCornerSheetRoom Q x₀ s, R < ‖B.c.x‖ →
          Q.raw.otherEndActualCutBilinear Q.selectedEnd B.c.x (B.c.v-B.c.w) (B.c.v-B.c.w)<1 →
          Z B.c.l=(B.c.x,B.c.w-B.c.v)) ∧
        ∀ B : OtherEndOriginalCornerSheetRoom Q x₀ s, R < ‖B.c.x‖ →
          Q.raw.otherEndActualCutBilinear Q.selectedEnd B.c.x (B.c.v-B.c.w) (B.c.v-B.c.w)<1 →
          ∀ᶠ p in 𝓝 (B.c.x,B.c.l), ∀ C : OtherEndOriginalCornerSheetRoom Q x₀ s,
            C.c.x=p.1 → C.c.l=p.2 →
            Q.raw.otherEndActualCutBilinear Q.selectedEnd C.c.x (C.c.v-C.c.w) (C.c.v-C.c.w)<1 →
            let I := fun y => (Q.endMetric y)⁻¹
            Z p.2=(p.1,otherEndWrittenUnitConormal I B.f p.1+otherEndWrittenUnitConormal I B.g p.1) := by
  obtain ⟨a,ha,hZ⟩ := Q.other_end_actual_every_remote_genuine_corner_reads_the_same_intrinsic_label_gap_function
  obtain ⟨b,_,hM⟩ := Q.other_end_actual_near_every_retained_original_corner_the_gap_vector_has_one_native_smooth_representative
  let R := max a b
  refine ⟨R,ha.trans (le_max_left _ _),?_⟩
  intro x₀ s
  obtain ⟨Z,hRead⟩ := hZ x₀ s
  refine ⟨Z,fun B hB hS => hRead B ((le_max_left a b).trans_lt hB) hS,?_⟩
  intro B hB hs
  have hF : ∀ᶠ y in 𝓝 B.c.x, a<‖y‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds
    ((le_max_left a b).trans_lt hB)
  have hFx : Tendsto Prod.fst (𝓝 (B.c.x,B.c.l)) (𝓝 B.c.x) := continuous_fst.continuousAt.tendsto
  have hFl : Tendsto Prod.snd (𝓝 (B.c.x,B.c.l)) (𝓝 B.c.l) := continuous_snd.continuousAt.tendsto
  filter_upwards [hFx.eventually hF,hFx.eventually (hM x₀ s B ((le_max_right a b).trans_lt hB) hs),
    hFl.eventually B.native_same_side_germ_is_automatic_in_a_label_neighborhood] with p hp hN hL
  intro C hc hl hSm
  have hPt : C.c.l.point=Q.selectedEnd.ι p.1 := C.c.marked.trans (congrArg Q.selectedEnd.ι hc)
  have hSide : C.c.l.germ=𝓝[B.A] (Q.selectedEnd.ι p.1) := by rw [←hl] at hL; exact hL.2.trans (congrArg (fun y => 𝓝[B.A] y) hPt)
  have hVec := hN C hc hSide hSm
  rw [←hl,hRead C (hc.symm ▸ hp) hSm,hc,←hVec]

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_intrinsic_label_gap_has_its_fixed_native_formula_on_the_joint_marked_corner_germ
