import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_METRIC_AND_ORIGINAL_KILLING_FIELD_ON_A_TRUE_OPEN_RETURN_WEDGE_TRANSFORM_BY_THE_DIFFERENTIAL_OF_THE_ACTUAL_COORDINATE_MAP_ON_THE_OLD_SPACETIME_R2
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
theorem on_two_independent_true_moving_normal_charts_the_same_stationary_germ_transports_the_original_g_F_T_and_any_scalar_built_stationary_bilinear_source_using_the_full_physical_angular_Jacobian
    (H:ClassificationInput (M:=M) (S:=S))(j j':SpaceTimeModel→M)(a:SpaceTimeModel→SpaceTimeModel)(t:ℝ)(z:SpaceTimeModel)
    (src:MDifferentiableAt STModel STModel j z)(tgt:MDifferentiableAt STModel STModel j' (a z))(ad:DifferentiableAt ℝ a z)
    (sur:Surjective (mfderiv STModel STModel j z))(bij:Bijective (mfderiv STModel STModel j' (a z)))
    (motion:(j'∘a)=ᶠ[𝓝 z](H.flow.eval t∘j)):
    let W:=mfderiv STModel STModel j z;let V:=mfderiv STModel STModel j' (a z);let D:=fderiv ℝ a z
    let x:=j z;let y:=j' (a z)
    (∀u v:SpaceTimeModel,H.g x (W u) (W v)=H.g y (V (D u)) (V (D v)) ∧
       H.F x (W u) (W v)=H.F y (V (D u)) (V (D v))) ∧
      H.actualWedgeKillingReading j' (a z)=D (H.actualWedgeKillingReading j z) ∧
      (∀u:SpaceTimeModel,H.g x (H.T x) (W u)=H.g y (H.T y) (V (D u))) ∧
      ∀(α β:M→ℝ),α y=α x→β y=β x→∀u v:SpaceTimeModel,
        α x*H.g x (W u) (W v)+β x*(H.g x (H.T x) (W u))*(H.g x (H.T x) (W v))=
        α y*H.g y (V (D u)) (V (D v))+β y*(H.g y (H.T y) (V (D u)))*(H.g y (H.T y) (V (D v))):=by
  intro W V D x y
  let φ:=H.flow.eval t
  have fd:MDifferentiableAt STModel STModel φ x:=(H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp)
  have az:MDifferentiableAt STModel STModel a z:=mdifferentiableAt_iff_differentiableAt.mpr ad
  have chain:=motion.mfderiv_eq (I:=STModel) (I':=STModel)
  rw [mfderiv_comp z tgt az,mfderiv_comp z fd src,mfderiv_eq_fderiv (f:=a)] at chain
  have eq(u:SpaceTimeModel):V (D u)=mfderiv STModel STModel φ x (W u):=
    congrArg (fun m:SpaceTimeModel→L[ℝ]SpaceTimeModel=>m u) chain
  have mark:y=φ x:=motion.self_of_nhds
  have values(u v:SpaceTimeModel):H.g x (W u) (W v)=H.g y (V (D u)) (V (D v)) ∧
      H.F x (W u) (W v)=H.F y (V (D u)) (V (D v)):=by
    rw [eq u,eq v,mark];exact ⟨(H.metric_stationary t).2 _ _ _,(H.field_stationary t).2 _ _ _⟩
  have read(J:SpaceTimeModel→M)(w:SpaceTimeModel)(onto:Surjective (mfderiv STModel STModel J w)):
      mfderiv STModel STModel J w (H.actualWedgeKillingReading J w)=H.T (J w):=by
    have yes:∃v:SpaceTimeModel,mfderiv STModel STModel J w v=H.T (J w):=onto _
    dsimp only [actualWedgeKillingReading];rw [dite_eq_left yes];exact Classical.choose_spec yes
  have Tr:H.actualWedgeKillingReading j' (a z)=D (H.actualWedgeKillingReading j z):=by
    apply bij.1
    change V (H.actualWedgeKillingReading j' (a z))=V (D (H.actualWedgeKillingReading j z))
    rw [show V (H.actualWedgeKillingReading j' (a z))=H.T y from read j' (a z) bij.2,eq _,show W (H.actualWedgeKillingReading j z)=H.T x from read j z sur,mark]
    exact (stationaryGenerator_pushforward H.flow H.T H.complete_generator t x fd).symm
  have cov(u:SpaceTimeModel):H.g x (H.T x) (W u)=H.g y (H.T y) (V (D u)):=by
    have both:=(values (H.actualWedgeKillingReading j z) u).1
    rw [show W (H.actualWedgeKillingReading j z)=H.T x from read j z sur,←Tr,show V (H.actualWedgeKillingReading j' (a z))=H.T y from read j' (a z) bij.2] at both
    exact both
  refine ⟨values,Tr,cov,?_⟩
  intro α β coef mass u v
  rw [coef,mass,(values u v).1,cov u,cov v]
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.on_two_independent_true_moving_normal_charts_the_same_stationary_germ_transports_the_original_g_F_T_and_any_scalar_built_stationary_bilinear_source_using_the_full_physical_angular_Jacobian
