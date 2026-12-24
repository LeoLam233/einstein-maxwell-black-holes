import TOD6_OTHER_END_ACTUAL_C30R_THE_WHOLE_TRUE_OUTGOING_NATIVE_CLOCK_AT_EVERY_NEARBY_ANGULAR_LABEL_OF_AN_ORIGINAL_SEPARATED_CORNER_BELONGS_TO_ONE_MAXIMAL_SIGNED_AFFINE_GENERATOR_WITH_ITS_ACTUAL_VELOCITY
import TOD6_OTHER_END_ACTUAL_C30R_POSITIVELY_ORIENTED_REACHABILITY_ON_THE_ACTUAL_MAXIMAL_PHYSICAL_GEODESIC_IS_AN_EQUIVALENCE_RELATION_ON_ORIGINAL_SPACETIME_PHASES_R2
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

open ClassificationInput
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart
theorem every_nearby_angular_label_and_every_original_outgoing_foot_sample_share_one_true_oriented_maximal_physical_ray_registered_by_their_actual_spacetime_points_and_differentials
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}{p:M}{D:H.OriginalOneSideCornerJetBox p}{b:Bool}{U:Set M}(A:D.ActualPhysicalFootChart b U):
    let V:=OriginalCornerTransversePlane D.axis;let E:=V×ℝ;let I:=𝓘(ℝ,E);let W:E:=(0,1)
    let L:=fun u:E=>(A.flow u,mfderiv I STModel A.flow u W)
    ∃d>0,∀y:V,‖y‖<d→∃Φ:ℝ→ℝ,Φ 0=0 ∧ StrictMono Φ ∧ ∀t∈Ico 0 d,
      Φ t∈H.originalCenteredAffineDomain (L (y,0)) ∧
        ∃a>0,H.originalCenteredAffinePhase (L (y,0)) (Φ t)=phaseScale a (L (y,t)):=by
  intro V E I W L
  let e:=extChartAt STModel p
  let j:E→SpaceTimeModel:=e ∘ A.flow
  have good:∀ᶠ v:E in 𝓝 0,∀a:ℝ,phaseOut p (j v,a • fderiv ℝ j v W)=phaseScale a (L v):=by
    have R:=A.each_true_corner_foot_writer_is_really_a_rank_three_immersion_in_its_original_physical_chart_and_its_clock_annihilates_all_tangent_vectors_on_the_original_closed_side
    filter_upwards [R,A.flow_smooth] with v fit fs
    intro a
    have ed:ContMDiffAt STModel STModel ∞ e (A.flow v):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using fit.1)
    have eq:fderiv ℝ j v W=chartForward p (A.flow v) (mfderiv I STModel A.flow v W):=by
      rw [show j=e∘A.flow from rfl,←mfderiv_eq_fderiv,mfderiv_comp v (ed.mdifferentiableAt (by simp)) (fs.mdifferentiableAt (by simp))]
      rfl
    apply Prod.ext
    · exact e.left_inv fit.1
    · change chartBackward p (A.flow v) (a • fderiv ℝ j v W)=a • mfderiv I STModel A.flow v W
      rw [map_smul,eq,chartBackward_forward p _ fit.1]
  obtain ⟨r,rp,read⟩:=Metric.mem_nhds_iff.mp good
  obtain ⟨δ,δp,block⟩:=A.the_actual_closed_corner_foot_flow_has_one_uniform_angular_disk_and_one_outgoing_native_width_filled_by_the_true_maximal_affine_generators_with_their_own_angular_origins
  let d:=min δ r
  have pos:0<d:=lt_min δp rp
  refine ⟨d,pos,?_⟩
  intro y hy
  have inr(t:ℝ)(ht:t∈Ico 0 d):(y,t)∈ball (0:E) r:=by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact max_lt (hy.trans_le (min_le_right ..)) (ht.2.trans_le (min_le_right ..))
  have init:phaseOut p (j (y,0),fderiv ℝ j (y,0) W)=L (y,0):=by
    have eq:=read (inr 0 ⟨le_rfl,pos⟩) 1
    simp only [one_smul,phaseScale] at eq
    exact Prod.ext (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  obtain ⟨Φ,φ0,strict,hit⟩:=block y (hy.trans_le (min_le_left ..))
  refine ⟨Φ,φ0,strict,?_⟩
  intro t ht
  obtain ⟨dom,a,ap,eq⟩:=hit t ⟨ht.1,ht.2.trans_le (min_le_left ..)⟩
  rw [← init]
  exact ⟨dom,a,ap,eq.trans (read (inr t ht) a)⟩
end ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart.every_nearby_angular_label_and_every_original_outgoing_foot_sample_share_one_true_oriented_maximal_physical_ray_registered_by_their_actual_spacetime_points_and_differentials
