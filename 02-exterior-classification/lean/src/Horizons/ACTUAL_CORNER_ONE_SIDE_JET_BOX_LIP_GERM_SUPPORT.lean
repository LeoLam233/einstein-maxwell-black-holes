import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_SMOOTH_ON_BALL
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_POINT_CLOSURE

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

omit [MeasurableSpace M] [BorelSpace M] in
theorem same_box_lip_actual_spatial_time_and_side_near_center
    (D : H.OriginalOneSideCornerJetBox p) :
    ∀ᶠ y in 𝓝 (0:OriginalCornerTransversePlane D.axis),
      ContDiffAt ℝ ∞ D.spatialActualLip y ∧ ContDiffAt ℝ ∞ D.timeActualLip y ∧
      D.spatialActualLip y ∈ closure D.physicalSpatialJetWindow ∧
      ((y:SpaceModel),D.lip (y:SpaceModel)) ∈ D.room := by
  let V := OriginalCornerTransversePlane D.axis
  let A : V →L[ℝ] SpaceModel := V.subtypeL
  let u := fun y : SpaceModel => D.bPlus (D.lip y • D.axis+y)
  obtain ⟨r,hr,ha,hu⟩ := D.same_box_lip_and_time_on_common_ball
  have hA : Tendsto A (𝓝 (0:V)) (𝓝 (0:SpaceModel)) := by
    simpa only [map_zero] using (A.continuous.continuousAt : ContinuousAt A (0:V)).tendsto
  let q := fun y : V => (A y,D.lip (A y))
  have hl : ContinuousAt D.lip (A (0:V)) := by
    simpa only [map_zero] using D.same_box_lip_and_time_contDiffAt.1.continuousAt
  have hq : ContinuousAt q 0 :=
    A.continuous.continuousAt.prodMk (hl.tendsto.comp A.continuous.continuousAt.tendsto)
  have hq0 : q 0 = (0:OriginalCornerVerticalDomain) := by simp [q,D.lip0]
  have hIn : ∀ᶠ y in 𝓝 (0:V), q y ∈ D.room := by
    apply hq.tendsto.eventually
    rw [hq0]
    exact D.room_open.mem_nhds D.room0
  filter_upwards [hA.eventually (ball_mem_nhds (0:SpaceModel) hr),hA.eventually (ball_mem_nhds (0:SpaceModel) D.v_pos),hIn]
    with y hyr hyv hyO
  have ha' : ContDiffAt ℝ ∞ D.lip (A y) := (ha (A y) hyr).contDiffAt (isOpen_ball.mem_nhds hyr)
  have hu' : ContDiffAt ℝ ∞ u (A y) := (hu (A y) hyr).contDiffAt (isOpen_ball.mem_nhds hyr)
  exact ⟨((ha'.comp y A.contDiff.contDiffAt).smul contDiffAt_const).add A.contDiff.contDiffAt,
    hu'.comp y A.contDiff.contDiffAt,D.actual_lip_spatial_point_in_closure_same_physical_window y hyv hyO,hyO⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_lip_actual_spatial_time_and_side_near_center
