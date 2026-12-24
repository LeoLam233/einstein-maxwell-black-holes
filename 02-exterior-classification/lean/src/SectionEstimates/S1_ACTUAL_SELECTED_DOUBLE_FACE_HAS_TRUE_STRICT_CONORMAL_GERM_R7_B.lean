import TOD4_TOD5_S1_ACTUAL_SELECTED_CORNER_CONTINUATIONS_READ_ON_TRUE_CLOSED_SIDE_R5
import TOD4_TOD5_S1_ACTUAL_SELECTED_CORNER_SIGNED_DIFFERENCE_STRICT_R2
import TOD4_S1_ACTUAL_TRUE_CONORMAL_STRICT_ON_NEARBY_FUTURE_CONES_R3
import TOD4_S1_ACTUAL_ORIGINAL_CAUSAL_ARC_CANNOT_STAY_IN_STRICT_GRAPH_GERM_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [MeasurableSpace M] [BorelSpace M]

namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

set_option maxHeartbeats 1700000 in
/-- On the actual selected closed branch, the genuine double-tag
corner stratum lies in a strict physical conormal germ. This
excludes a finite or infinitesimal rough causal stay there on
the selected branch, not merely a null-generator segment. -/
theorem actualS1_same_selected_double_face_has_true_strict_conormal_germ
    (D : H.OriginalOneSideCornerJetBox p) (side : Set M)
    (W : FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))))
    (same : ∀ᶠ q in 𝓝 p,q∈side ↔
      D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel) <
        (D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q∈H.outside) :
    ActualS1StrictConormalGerm H (closure side∩(H.HplusClosed∩H.HminusClosed)) p := by
  let e := extChartAt STModel p
  let z := e p
  let w := fun q : SpaceTimeModel=>D.frame.symm (q-z)
  let τ := fun q=>(w q).1
  let x := fun q=>(w q).2
  let g := fun q=>τ q-D.lowerSpatialContinuation (x q)
  let f := fun q=>D.upperSpatialContinuation (x q)-τ q
  let d := g-f
  let R := originalCornerVerticalTrueRightInverse D.axis D.unit_axis
  let G := coordTensor H.g p
  let V := writtenTime H.timeDirection p
  let O := e.target ∩ (R ∘ x) ⁻¹' D.room
  have ps : p∈e.source := mem_extChartAt_source p
  have zw : x z=0 := by simp [x,w]
  have zo : z∈O := ⟨e.map_source ps,by change R (x z)∈D.room;rw [zw,map_zero];exact D.room0⟩
  have wc : ContDiff ℝ ∞ w := D.frame.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have xr : ContDiff ℝ ∞ (R ∘ x) := R.contDiff.comp wc.snd
  have Oo : IsOpen O := (isOpen_extChartAt_target p).inter (D.room_open.preimage xr.continuous)
  have DS : ContDiffOn ℝ ∞ d O := by
    have jt := wc.fst.contDiffOn (s:=O)
    have into : MapsTo (R ∘ x) O D.room := fun _ X=>X.2
    have up := (D.jp_smooth.comp xr.contDiffOn into).fst
    have low := (D.jq_smooth.comp xr.contDiffOn into).fst
    exact (jt.sub low).sub (up.sub jt)
  have DC := DS.continuousOn_fderiv_of_isOpen Oo (by simp)
  obtain ⟨⟨up,uJ⟩,⟨low,lJ⟩⟩ := D.same_box_center_continuations_have_original_first_jet
  have u : DifferentiableAt ℝ D.upperSpatialContinuation (x z) := zw.symm ▸ up.differentiableAt (by simp)
  have l : DifferentiableAt ℝ D.lowerSpatialContinuation (x z) := zw.symm ▸ low.differentiableAt (by simp)
  have uh := (original_corner_written_height_inequalities_exact_ambient_conormals D.frame z z
    D.upperSpatialContinuation u).2
  have lh := (original_corner_written_height_inequalities_exact_ambient_conormals D.frame z z
    D.lowerSpatialContinuation l).1
  have diff := (lh.sub uh).fderiv
  change fderiv ℝ d z=originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation (x z))-
    (-originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation (x z))) at diff
  have df : fderiv ℝ d z=D.upperLipCovector+D.lowerLipCovector := by
    rw [diff,sub_neg_eq_add,add_comm,zw,uJ,lJ]
    rfl
  have pos (a : SpaceTimeModel) (A : ChartCausal G V z a) : 0<fderiv ℝ d z a := by
    rw [df]
    exact D.actualS1_same_selected_corner_sum_differential_strict W a A
  have C : ChartCone G O V :=
    actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction
      p inter_subset_left
  have GC : ContinuousOn (chartB G) O := (actualChartB_smooth H.g H.g_smooth p).continuousOn.mono inter_subset_left
  have good := actualS1_original_conormal_stays_positive_on_nearby_true_future_directions G V O Oo z zo
    C GC (fderiv ℝ d) DC pos
  have ec := (continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds ps)
  have heights := D.actualS1_same_selected_corner_heights_read_on_own_closed_side side same
  have J : ∀ᶠ y in 𝓝 p,y∈e.source ∧ e y∈O ∧
      (∀ a,ChartCausal G V (e y) a→0<fderiv ℝ d (e y) a) ∧
      (y∈closure side∩(H.HplusClosed∩H.HminusClosed)→d (e y)=0) := by
    filter_upwards [(isOpen_extChartAt_source p).mem_nhds ps,ec.tendsto.eventually good,heights] with y Y A B
    refine ⟨Y,A.1,A.2,fun K=>?_⟩
    have hP := (B K.1).1.mp K.2.1
    have hM := (B K.1).2.mp K.2.2
    change ((w (e y)).1-D.lowerSpatialContinuation (w (e y)).2)-
      (D.upperSpatialContinuation (w (e y)).2-(w (e y)).1)=0
    change (w (e y)).1=D.upperSpatialContinuation (w (e y)).2 at hP
    change (w (e y)).1=D.lowerSpatialContinuation (w (e y)).2 at hM
    simp only [←hP,←hM,sub_self]
  obtain ⟨B,I,Bo,Bp⟩ := mem_nhds_iff.mp J
  refine ⟨p,B,d,Bo,Bp,fun _ Y=>(I Y).1,fun y Y K=>?_⟩
  have F := I Y
  exact ⟨F.2.2.2 K,(DS.contDiffAt (Oo.mem_nhds F.2.1)).differentiableAt (by simp),
    fun a A=>(F.2.2.1 a A).ne'⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.actualS1_same_selected_double_face_has_true_strict_conormal_germ

