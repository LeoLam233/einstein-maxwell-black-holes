import TOD6_OTHER_END_ACTUAL_JOINT_CORNER_PACKET_AT_MARKED_POINT
import TOD6_OTHER_END_ACTUAL_FAR_SAME_CORNER_ALL_ROWS_AND_EXACT_NORMALS_R8
import TOD6_OTHER_END_ACTUAL_SAME_CORNER_SIGNED_CUT_DIFFERENTIALS_R2
import TOD6_OTHER_END_ACTUAL_PULL_SUPPLIED_TWO_SIGNED_GERMS_R3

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
  [MeasurableSpace M] [BorelSpace M]

/-- The original corner label supplies both actual end-cut inequalities
and two fixed-frame opposite rows from that very same null pair. -/
theorem OriginalKIDEndContext.other_end_actual_same_far_corner_cut_signs_and_all_native_rows
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (s : ℝ) (hS : s=1 ∨ s= -1) :
    ∃ R : ℝ, ∀ x : SpaceModel, R < ‖x‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      l.point = Q.selectedEnd.ι x → l.point ∈ Q.raw.HplusClosed → l.point ∈ Q.raw.HminusClosed →
      let p := Q.selectedEnd.ι x
      let J := mfderiv CutModel STModel Q.selectedEnd.ι x
      let G := Q.actualOtherEndNativeFrameMetric x
      let L := Q.actualOtherEndNativeKillingSkewMatrix x
      let Lstar := physicalPointDual G L s
      ∃ side : Set M, ∃ f g : SpaceModel → ℝ, ∃ v w : SpaceModel, ∃ c d a b : ℝ,
        let k : Ix4 → ℝ := Fin.cases (1:ℝ) (fun i : Ix3 => v i)
        let m : Ix4 → ℝ := Fin.cases (1:ℝ) (fun i : Ix3 => w i)
        IsOpen side ∧ p ∈ closure side ∧ side ⊆ Q.raw.outside ∧ l.germ = 𝓝[side] p ∧
        f x = 0 ∧ g x = 0 ∧ ContDiffAt ℝ ∞ f x ∧ ContDiffAt ℝ ∞ g x ∧
        (∀ᶠ y in 𝓝 x, Q.selectedEnd.ι y ∈ side ↔ 0 < f y ∧ 0 < g y) ∧
        0 < c ∧ 0 < d ∧ v ≠ w ∧
        (∀ u : SpaceModel, fderiv ℝ f x u = c * Q.raw.g p (J (-v)) (J u)) ∧
        (∀ u : SpaceModel, fderiv ℝ g x u = d * Q.raw.g p (J w) (J u)) ∧
        Q.raw.g p (J v) (J v) = 1 ∧ Q.raw.g p (J w) (J w) = 1 ∧
        (∀ j, ∑ i, k i*L i j = a*(∑ i, k i*G i j)) ∧
        (∀ j, ∑ i, m i*L i j = (-a)*(∑ i, m i*G i j)) ∧
        (∀ j, ∑ i, k i*Lstar i j = b*(∑ i, k i*G i j)) ∧
        (∀ j, ∑ i, m i*Lstar i j = (-b)*(∑ i, m i*G i j)) ∧
        (∑ i, Q.normOriginalKIDValueVec x i*k i) = 0 ∧
        (∑ i, Q.normOriginalKIDValueVec x i*m i) = 0 := by
  obtain ⟨R,hR⟩ := Q.other_end_actual_far_same_corner_produces_all_rows_and_same_physical_normals s hS
  refine ⟨max R Q.selectedEnd.R₀,?_⟩
  intro x hx l hX hP hM p J G L Lstar
  have hR' : R < ‖x‖ := (le_max_left _ _).trans_lt hx
  have hTail : Q.selectedEnd.R₀ < ‖x‖ := (le_max_right _ _).trans_lt hx
  obtain ⟨D,hW,side,F,U,hO,hC,hSub,hSide,hF,hU,hCF,hCU,hDF,hDU,hSign,hK⟩ :=
    Q.other_end_actual_transport_joint_corner_packet_to_marked_point x l hX hP hM
  have hMixed := Q.other_end_actual_Killing_form_no_mixed_on_supplied_same_lip p D hK
  obtain ⟨v,w,c,d,a,b,hc,hd,hNeg,hPos,hVW,hv,hw,hLv,hLw,hSv,hSw,hTv,hTw⟩ :=
    hR x hR' D hW hMixed
  let j := (extChartAt STModel p) ∘ Q.selectedEnd.ι
  obtain ⟨hf,hg,hCf,hCg,hDf,hDg,hRead⟩ := Q.raw.actual_original_corner_marked_cut_pull_same_signed_pair
    Q.selectedEnd x hTail side F U hF hU hCF hCU hSign
  have hDf' := hDf.trans (congrArg (fun d => d.comp (fderiv ℝ j x)) hDF)
  have hDg' := hDg.trans (congrArg (fun d => d.comp (fderiv ℝ j x)) hDU)
  obtain ⟨hD₁,hD₂⟩ := Q.raw.other_end_actual_same_corner_signed_cut_differentials
    Q.selectedEnd x v w hTail c d D (F ∘ j) (U ∘ j) hNeg hPos hDf' hDg'
  exact ⟨side,F ∘ j,U ∘ j,v,w,c,d,a,b,hO,hC,hSub,hSide,hf,hg,hCf,hCg,hRead,hc,hd,hVW,
    hD₁,hD₂,hv,hw,hLv,hLw,hSv,hSw,hTv,hTw⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_same_far_corner_cut_signs_and_all_native_rows