import TOD6_OTHER_END_ACTUAL_THE_GENUINE_COVARIANT_EQUATION_OF_THE_ORIGINAL_INCOMING_SCREEN_FRAME_AND_ITS_FULL_LAUNCH_GERM_SURVIVE_THE_AFFINE_HORIZON_NORMALIZATION_R3
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_ZERO_DISPLACEMENT_RADIAL_TRANSPORT_FIXES_THE_GENERATOR_AND_THE_COMPLETE_ORIGINAL_PHYSICAL_PHASE
import TOD6_OTHER_END_ACTUAL_THE_NATIVE_LONGITUDINAL_KAPPA_ALONG_EVERY_CLOSED_RADIAL_FIRST_DISK_FOLLOWS_FROM_THE_PHYSICAL_SPEED_CURVATURE_AND_RADICAL_CLOCK
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- At zero radial displacement the true transported vector is the incoming
physical velocity, throughout an interval of generator clock times. Thus its
time derivative at rest can be read without a differentiation hypothesis on
the incoming velocity away from the orbit. -/
theorem ClassificationInput.other_end_actual_original_radial_commutator_initial_value_uses_only_the_genuine_physical_clock_rate_of_the_same_generator
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (o:SpaceTimeModel) (T:SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (γ:ℝ→M) (L v:(t:ℝ)→TVec (γ t)) (κ:ℝ) (d:SpaceTimeModel) (hp:γ 0∈(extChartAt STModel p).source)
    (hx:HasDerivAt (fun t:ℝ => (extChartAt STModel p) (γ t)) (chartForward p (γ 0) (L 0)) 0)
    (hL:HasDerivAt (fun t:ℝ => chartForward p (γ t) (L t)) d 0)
    (hκ:d+chartGamma (coordTensor H.g p) ((extChartAt STModel p) (γ 0)) (chartForward p (γ 0) (L 0)) (chartForward p (γ 0) (L 0))=κ • chartForward p (γ 0) (L 0)) :
    let F:=fun q:ℝ×ℝ => H.actualExpBase (γ q.1,q.2 • v q.1)
    let K:=fun q:ℝ×ℝ => (H.generatorActualTransportEnd ((γ q.1,q.2 • v q.1),L q.1)).2
    let j:=fun q:ℝ×ℝ => T.symm ((extChartAt STModel p) (F q)-o)
    let V:=fun q:ℝ×ℝ => T.symm (chartForward p (F q) (K q))
    let G:=nullFluxBoxMetric (coordTensor H.g p) o T
    DifferentiableAt ℝ j (0,0) → DifferentiableAt ℝ V (0,0) → normCutPullNabla G j V (0,0) (1,0)=κ • V (0,0) := by
  dsimp only
  let F:=fun q:ℝ×ℝ => H.actualExpBase (γ q.1,q.2 • v q.1)
  let K:=fun q:ℝ×ℝ => (H.generatorActualTransportEnd ((γ q.1,q.2 • v q.1),L q.1)).2
  let e:=extChartAt STModel p
  let j:=fun q:ℝ×ℝ => T.symm (e (F q)-o)
  let V:=fun q:ℝ×ℝ => T.symm (chartForward p (F q) (K q))
  let G:=nullFluxBoxMetric (coordTensor H.g p) o T
  intro hJ hV
  have hX:=H.other_end_actual_original_frame_clock_and_radical_covariant_law_are_read_exactly_in_the_selected_affine_horizon_room
    p o T γ L (L 0) d κ hp hx hL hκ
  let k:=fun t:ℝ => T.symm (chartForward p (γ t) (L t))
  let x:=fun t:ℝ => T.symm (e (γ t)-o)
  have hEqF (t:ℝ):F (t,0)=γ t:=by
    change H.actualExpBase (γ t,(0:ℝ) • v t)=γ t
    rw [zero_smul];exact congrArg Prod.fst (H.actualExpPhase_zero_launch _)
  have hEqK (t:ℝ):K (t,0)=L t:=by
    change (H.generatorActualTransportEnd ((γ t,(0:ℝ) • v t),L t)).2=L t
    have h0:(0:ℝ) • v t=(0:SpaceTimeModel):=zero_smul ℝ _
    exact (congrArg (fun w:SpaceTimeModel => (H.generatorActualTransportEnd ((γ t,w),L t)).2) h0).trans (congrArg Prod.snd (H.other_end_actual_original_zero_displacement_radial_transport_fixes_the_entire_true_frame (γ t) (L t)))
  have hj (t:ℝ):j (t,0)=x t:=congrArg (fun y:M => T.symm (e y-o)) (hEqF t)
  have hv (t:ℝ):V (t,0)=k t:=by change T.symm (chartForward p (F (t,0)) (K (t,0)))=_;rw [hEqF,hEqK]
  have hi:HasDerivAt (fun t:ℝ => (t,(0:ℝ))) (1,0) 0:=(hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
  have hJ':HasFDerivAt j (fderiv ℝ j (0,0)) (0,0):=hJ.hasFDerivAt
  have hV':HasFDerivAt V (fderiv ℝ V (0,0)) (0,0):=hV.hasFDerivAt
  have h0:HasDerivAt (fun t:ℝ => j (t,0)) (k 0) 0:=hX.1.congr_of_eventuallyEq (Eventually.of_forall hj)
  have h1:HasDerivAt (fun t:ℝ => V (t,0)) (T.symm d) 0:=hX.2.1.congr_of_eventuallyEq (Eventually.of_forall hv)
  have hA:fderiv ℝ j (0,0) (1,0)=k 0:=(hJ'.comp_hasDerivAt_of_eq 0 hi (show (fun t:ℝ => (t,(0:ℝ))) 0=(0,0) from rfl)).unique h0
  have hB:fderiv ℝ V (0,0) (1,0)=T.symm d:=(hV'.comp_hasDerivAt_of_eq 0 hi (show (fun t:ℝ => (t,(0:ℝ))) 0=(0,0) from rfl)).unique h1
  change fderiv ℝ V (0,0) (1,0)+chartGamma G (j (0,0)) (fderiv ℝ j (0,0) (1,0)) (V (0,0))=κ • V (0,0)
  rw [hB,hA,hj 0,hv 0]
  exact hX.2.2

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_radial_commutator_initial_value_uses_only_the_genuine_physical_clock_rate_of_the_same_generator
