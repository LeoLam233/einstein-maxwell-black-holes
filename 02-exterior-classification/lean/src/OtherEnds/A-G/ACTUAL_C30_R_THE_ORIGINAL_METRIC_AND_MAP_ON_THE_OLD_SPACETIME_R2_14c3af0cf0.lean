import TOD2_CORNER_GNC_ACTUAL_FOUR_BOOST_TRUE_LINEAR_R2
import STATIONARY_GENERATOR_PUSHFORWARD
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

namespace ClassificationInput
noncomputable def actualWedgeKillingReading (H:ClassificationInput (M:=M) (S:=S))(j:SpaceTimeModel→M)(z:SpaceTimeModel):SpaceTimeModel:=
  open Classical in if h:∃v:SpaceTimeModel,mfderiv STModel STModel j z v=H.T (j z) then Classical.choose h else 0

theorem in_the_original_physical_wedge_a_return_identity_on_the_open_side_for_the_same_true_chart_forces_both_the_actual_metric_and_the_actual_stationary_generator_to_transform_by_its_real_jacobian
    (H:ClassificationInput (M:=M) (S:=S))(j:SpaceTimeModel→M)(a:SpaceTimeModel→SpaceTimeModel)(t:ℝ)(z:SpaceTimeModel)
    (src:MDifferentiableAt STModel STModel j z)(tgt:MDifferentiableAt STModel STModel j (a z))(ad:DifferentiableAt ℝ a z)
    (sur:Surjective (mfderiv STModel STModel j z))(bij:Bijective (mfderiv STModel STModel j (a z)))
    (returnGerm:(j∘a)=ᶠ[𝓝 z](H.flow.eval t∘j)):
    let W:=fun v:SpaceTimeModel=>mfderiv STModel STModel j v
    let g:=fun v u w:SpaceTimeModel=>H.g (j v) (W v u) (W v w)
    (∀u w:SpaceTimeModel,g z u w=g (a z) (fderiv ℝ a z u) (fderiv ℝ a z w)) ∧
    H.actualWedgeKillingReading j (a z)=fderiv ℝ a z (H.actualWedgeKillingReading j z):=by
  intro W g
  let φ:=H.flow.eval t
  have fd:MDifferentiableAt STModel STModel φ (j z):=(H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp)
  have az:MDifferentiableAt STModel STModel a z:=mdifferentiableAt_iff_differentiableAt.mpr ad
  have r:=returnGerm.mfderiv_eq (I:=STModel) (I':=STModel)
  rw [mfderiv_comp z tgt az,mfderiv_comp z fd src,mfderiv_eq_fderiv (f:=a)] at r
  have eq(u:SpaceTimeModel):W (a z) (fderiv ℝ a z u)=mfderiv STModel STModel φ (j z) (W z u):=
    congrArg (fun m:SpaceTimeModel→L[ℝ]SpaceTimeModel=>m u) r
  have mark:j (a z)=φ (j z):=returnGerm.self_of_nhds
  have vector(v:SpaceTimeModel)(onto:Surjective (W v)):W v (H.actualWedgeKillingReading j v)=H.T (j v):=by
    have own:∃w:SpaceTimeModel,mfderiv STModel STModel j v w=H.T (j v):=onto _
    dsimp only [actualWedgeKillingReading]
    rw [dite_eq_left own]
    exact Classical.choose_spec own
  constructor
  · intro u w
    change H.g (j z) (W z u) (W z w)=H.g (j (a z)) (W (a z) (fderiv ℝ a z u)) (W (a z) (fderiv ℝ a z w))
    rw [eq u,eq w,mark];exact (H.metric_stationary t).2 _ _ _
  · apply bij.1
    change W (a z) (H.actualWedgeKillingReading j (a z))=W (a z) (fderiv ℝ a z (H.actualWedgeKillingReading j z))
    rw [vector (a z) bij.2,eq _,vector z sur,mark]
    exact (stationaryGenerator_pushforward H.flow H.T H.complete_generator t (j z) fd).symm
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.in_the_original_physical_wedge_a_return_identity_on_the_open_side_for_the_same_true_chart_forces_both_the_actual_metric_and_the_actual_stationary_generator_to_transform_by_its_real_jacobian
