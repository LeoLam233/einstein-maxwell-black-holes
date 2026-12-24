import C30RSeatEndsUnifiedOrdinary
import TOD6_OTHER_END_ACTUAL_C30R_ACTUAL_HORIZON_EVENTS_IN_ONE_OPEN_ORDINARY_NEIGHBORHOOD_AND_EACH_OFF_CENTER_GERM_ARE_RECONSTRUCTED_BY_THAT_SAME_PHYSICAL_NATIVE_TIME_AND_ANGLE_READER_R3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The coordinate representation used to construct the actual angular
manifold reconstructs its *own* section height from the original physical
time reader. An independent choice of a zero-time disk is not necessary. -/
theorem any_centered_true_ordinary_screen_of_the_actual_marked_cut_recovers_its_own_smooth_height_and_its_genuine_physical_section_germ_from_the_original_reader
    {H:ClassificationInput (M:=M) (S:=S)}{X:Type*}[TopologicalSpace X]
    (q:X→M)(x:X)(ordinary:∀y,q y∈H.Hplus)(A:OriginalNormalizedSmoothNullLeafRoom H (q x))
    (e:OpenPartialHomeomorph X (ℝ×ℝ))(center:x∈e.source)
    (screen:∀u∈e.source,(A.read (q u)).2.1=e u)
    (writer:ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel ∞ (q∘e.symm) (e x)):
    e x=0 ∧ ∃f:(ℝ×ℝ)→ℝ,f 0=0 ∧ ContDiffAt ℝ ∞ f 0 ∧
      (q∘e.symm)=ᶠ[𝓝 0](fun y=>A.toPhysical (f y,(y,0))):=by
  have ez:e x=0:=(screen x center).symm.trans (congrArg (fun w:OriginalGeneratorTubeParameters=>w.2.1) A.read_center)
  have target:(0:ℝ×ℝ)∈e.target:=ez ▸ e.map_source center
  have inv:e.symm (0:ℝ×ℝ)=x:=by rw [←ez];exact e.left_inv center
  have im:(q∘e.symm) (0:ℝ×ℝ)=q x:=congrArg q inv
  have orig:ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel ∞ (q∘e.symm) 0:=ez ▸ writer
  have r:ContMDiffAt STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) ∞ A.read ((q∘e.symm) (0:ℝ×ℝ)):=by rw [im];exact A.smooth_read.self_of_nhds
  have coord:ContDiffAt ℝ ∞ (A.read∘(q∘e.symm)) (0:ℝ×ℝ):=contMDiffAt_iff_contDiffAt.mp (r.comp _ orig)
  let f:=fun y:ℝ×ℝ=>(A.read (q (e.symm y))).1
  have fz:f 0=0:=by change (A.read (q (e.symm 0))).1=0;rw [inv,A.read_center];rfl
  have jt:Tendsto (q∘e.symm) (𝓝 (0:ℝ×ℝ)) (𝓝 (q x)):=im ▸ orig.continuousAt.tendsto
  have around:∀ᶠ m:M in 𝓝 (q x),m∈H.HplusClosed→
      A.toPhysical ((A.read m).1,((A.read m).2.1,0))=m:=by
    have v:=(A.the_same_original_ordinary_time_and_angle_reader_reconstructs_every_true_nearby_horizon_event_and_is_continuous_at_all_nearby_receiving_centers (ordinary x)).self_of_nhds.2.2
    have at0:A.actualTimeAngleSweep 0=q x:=A.to_zero
    rwa [at0] at v
  refine ⟨ez,f,fz,coord.fst,?_⟩
  filter_upwards [e.open_target.mem_nhds target,jt.eventually around] with v sup recover
  have ang:(A.read (q (e.symm v))).2.1=v:=(screen _ (e.map_target sup)).trans (e.right_inv sup)
  have raw:=recover (ordinary (e.symm v)).1
  change A.toPhysical ((A.read (q (e.symm v))).1,((A.read (q (e.symm v))).2.1,0))=q (e.symm v) at raw
  rw [ang] at raw
  exact raw.symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.any_centered_true_ordinary_screen_of_the_actual_marked_cut_recovers_its_own_smooth_height_and_its_genuine_physical_section_germ_from_the_original_reader
