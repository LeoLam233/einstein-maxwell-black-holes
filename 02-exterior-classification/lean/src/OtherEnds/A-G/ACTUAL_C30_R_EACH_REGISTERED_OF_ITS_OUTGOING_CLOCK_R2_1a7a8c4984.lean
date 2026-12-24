import TOD6_OTHER_END_ACTUAL_EVERY_TRUE_NULL_ARC_IN_THE_SELECTED_CLOSED_HALF_OF_A_CORNER_WINDOW_HAS_CONSTANT_GENERATOR_ANGLE_INCLUDING_ITS_REAL_ENDPOINTS_WITHOUT_A_LIFT_R3
import GEODESIC_ACTUAL_LIFTED_ENDPOINT_JET
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart
variable [MeasurableSpace M] [BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}{p:M}{D:H.OriginalOneSideCornerJetBox p}{up:Bool}{side:Set M}
def trueOutgoingCornerRay(B:D.ActualPhysicalFootChart up side)(t:ℝ):M:=B.flow (0,t)
def trueOutgoingClockColumn(B:D.ActualPhysicalFootChart up side):SpaceTimeModel:=
  mfderiv 𝓘(ℝ,OriginalCornerTransversePlane D.axis×ℝ) STModel B.flow 0 (0,1)
theorem its_outgoing_clock_column_is_the_nonzero_true_null_initial_velocity_and_its_short_positive_ray_lies_on_the_original_selected_closed_side (B:D.ActualPhysicalFootChart up side):
    let f:=B.trueOutgoingCornerRay;let k:=B.trueOutgoingClockColumn
    f 0=p ∧ velocity f 0=k ∧ k≠0 ∧ H.g p k k=0 ∧
      ∀ᶠ t:ℝ in 𝓝 0,MDifferentiableAt RModel STModel f t ∧ (0<t→
        f t∈closure side∩(if up then H.HplusClosed else H.HminusClosed) ∧
        H.g (f t) (velocity f t) (velocity f t)=0):=by
  intro f k
  let V:=OriginalCornerTransversePlane D.axis;let I:=𝓘(ℝ,V×ℝ)
  let d:ℝ→L[ℝ](V×ℝ):=ContinuousLinearMap.inr ℝ V ℝ
  have d0:d 0=0:=map_zero _
  have g(t:ℝ):MDifferentiableAt RModel I d t:=mdifferentiableAt_iff_differentiableAt.mpr d.differentiableAt
  have dt:Tendsto d (𝓝 0) (𝓝 0):=d0 ▸ d.continuous.tendsto 0
  have v(t:ℝ)(r:MDifferentiableAt I STModel B.flow (d t)):velocity f t=mfderiv I STModel B.flow (d t) (0,1):=by
    change mfderiv RModel STModel (B.flow ∘ d) t (1:ℝ)=_
    rw [mfderiv_comp t r (g t),mfderiv_eq_fderiv,d.hasFDerivAt.fderiv];rfl
  have bs:MDifferentiableAt I STModel B.flow 0:=B.flow_smooth.self_of_nhds.mdifferentiableAt (by simp)
  have rs:MDifferentiableAt STModel I B.read (B.flow 0):=B.flow_zero.symm ▸ B.read_smooth.self_of_nhds.mdifferentiableAt (by simp)
  have inv:(B.read∘B.flow)=ᶠ[𝓝 0]id:=B.read_flow
  have back:=inv.mfderiv_eq (I:=I) (I':=I)
  rw [mfderiv_comp 0 rs bs,mfderiv_id] at back
  have non:k≠0:=by
    intro h
    have b:mfderiv STModel I B.read (B.flow 0) k=((0:V),1):=congrArg (fun T:((V×ℝ)→L[ℝ](V×ℝ))=>T (0,1)) back
    let G:SpaceTimeModel→L[ℝ](V×ℝ):=mfderiv STModel I B.read (B.flow 0)
    have g0:G k=0:=(congrArg G h).trans (map_zero G)
    have b:=g0.symm.trans b
    exact zero_ne_one (congrArg Prod.snd b)
  have y:(0:V)∈ball 0 B.width:=mem_ball_self B.positive_width
  have pz:f 0=p:=B.flow_zero
  have vel:velocity f 0=k:=v 0 (d0.symm ▸ bs)
  have null:H.g (f 0) k k=0:=(B.true_metric _ y 0 ⟨le_rfl,B.positive_width.le⟩).1 (0,1)
  refine ⟨pz,vel,non,pz ▸ null,?_⟩
  filter_upwards [dt.eventually B.flow_smooth,dt.eventually B.side_face,Iio_mem_nhds B.positive_width] with t s h far
  have reg:=s.mdifferentiableAt (by simp)
  refine ⟨reg.comp t (g t),fun tp=>⟨h tp,?_⟩⟩
  rw [v t reg]
  exact (B.true_metric _ y t ⟨tp.le,far.le⟩).1 (0,1)
end ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart.its_outgoing_clock_column_is_the_nonzero_true_null_initial_velocity_and_its_short_positive_ray_lies_on_the_original_selected_closed_side
