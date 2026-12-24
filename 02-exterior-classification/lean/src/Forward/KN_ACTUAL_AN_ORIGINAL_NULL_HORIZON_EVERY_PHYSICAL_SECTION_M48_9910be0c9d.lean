import TOD6_HORIZON_GENERATOR_ACTUAL_CONTINUOUS_STATIONARY_BARRIER_R3
import STATIONARY_GENERATOR_PUSHFORWARD
import integration_tod3.RestActualOriginalPhysicalEndReceipt

/-! The required inner approach is not a preassigned zero of f on
a maximal graph. Approach the actual null stationary orbit in spacetime,
then move each point along its own original orbit to the physical section.
The graph's clock can diverge: the identity for f is exact at each point. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic
open scoped Manifold Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_squared_stationary_norm_is_the_same_on_a_point_and_every_original_translated_representative
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (t:ℝ):
    let F:=fun x=>H.g x (H.T x) (H.T x)
    F (H.flow.eval t p)=F p:=by
  intro F
  have hφ:MDifferentiableAt STModel STModel (H.flow.eval t) p:=(H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp)
  have hT:=stationaryGenerator_pushforward H.flow H.T H.complete_generator t p hφ
  have h:=(H.metric_stationary t).2 p (H.T p) (H.T p)
  rw [hT] at h
  exact h.symm

theorem kn_actual_an_angular_zero_over_a_real_horizon_generator_fixes_the_original_norm_limit_on_every_section_of_the_actual_quotient
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (x:M) (k:TVec x) (ℓ:ℝ) (null:H.g x k k=0) (drift:H.T x=ℓ • k)
    (U:Set M) (approach:x∈closure (H.outside∩U)):
    let F:=fun z=> -(H.g z (H.T z) (H.T z))
    ∃η:ℕ→H.actualOutsideOpen,(∀n,(η n).val∈U) ∧ Tendsto (fun n=>(η n).val) atTop (𝓝 x) ∧
      (∀n,F (σ (H.actualOrbitProjection (η n))).val=F (η n).val) ∧
      Tendsto (fun n=>F (σ (H.actualOrbitProjection (η n))).val) atTop (𝓝 0):=by
  intro F
  have base (v:H.actualOutsideOpen):
      F v.val=F (D.product (0,H.actualOrbitProjection v)).val:=by
    let w:=D.product.symm v
    have rwv:D.product (w.1,w.2)=v:=D.product.apply_symm_apply v
    have orb:H.actualOrbitProjection v=w.2:=by rw [←rwv,D.orbit]
    have hflow:v.val=H.flow.eval w.1 (D.product (0,w.2)).val:=rwv ▸ D.flow w.1 w.2
    rw [orb,hflow]
    exact congrArg Neg.neg (kn_actual_the_squared_stationary_norm_is_the_same_on_a_point_and_every_original_translated_representative H _ _)
  let _ : SecondCountableTopology M:=H.secondCountable
  obtain ⟨s,mem,lim⟩:=mem_closure_iff_seq_limit.mp approach
  let η:=fun n:ℕ=>(⟨s n,(mem n).1⟩:H.actualOutsideOpen)
  have eq (n:ℕ):F (σ (H.actualOrbitProjection (η n))).val=F (η n).val:=by
    rw [base (σ (H.actualOrbitProjection (η n))),sec,←base (η n)]
  have fx:F x=0:=by simp [F,drift,null,map_smul]
  have fl:Tendsto (fun n=>F (η n).val) atTop (𝓝 0):=by
    rw [←fx]
    exact (H.actual_stationary_square_continuous.neg.tendsto x).comp lim
  exact ⟨η,fun n=>(mem n).2,lim,eq,fl.congr (fun n=>(eq n).symm)⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_an_angular_zero_over_a_real_horizon_generator_fixes_the_original_norm_limit_on_every_section_of_the_actual_quotient
