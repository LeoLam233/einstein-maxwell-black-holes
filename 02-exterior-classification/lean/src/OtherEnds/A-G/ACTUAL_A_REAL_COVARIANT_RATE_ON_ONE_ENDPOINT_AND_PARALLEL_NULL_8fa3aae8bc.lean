import TOD6_OTHER_END_ACTUAL_AT_THE_TRUE_END_OF_EVERY_SMALL_FIRST_RADIAL_FLIGHT_IN_THE_ORIGINAL_CHART_THE_ACTUAL_TRANSPORTED_NULL_VECTOR_HAS_THE_TIME_JET_WITH_RATE_KAPPA_AGAINST_THE_REAL_DISK_TIME_VELOCITY_R4
open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_final_physical_first_flight_time_jet_from_a_selected_true_chart_covariant_ray_rate_without_restricting_the_chart_to_its_axis_point
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (γ:ℝ→M) (L:(p:M)→TVec p)
    (E:Fin 2→ℝ→SpaceTimeModel) (κ:ℝ) (a:ℝ×ℝ) :
    let e:=extChartAt STModel p
    let w:=fun t:ℝ => a.1 • E 0 t+a.2 • E 1 t
    let P:=fun q:ℝ×ℝ => H.actualExpBase (γ q.1,q.2 • w q.1)
    let j:=fun q:ℝ×ℝ => e (P q)
    let Y:=fun q:ℝ×ℝ => chartForward p (P q) (H.generatorActualTransportEnd ((γ q.1,q.2 • w q.1),L (γ q.1))).2
    P (0,1)∈e.source → ContDiffAt ℝ (1+1) j (0,1) → ContDiffAt ℝ (1+1) Y (0,1) →
      normCutPullNabla (coordTensor H.g p) j Y (0,1) (1,0)=κ • Y (0,1) →
    let F:=H.originalMarkedOrbitDisk γ E a
    let K:=fun t:ℝ => chartForward p (F t) (H.originalMarkedOrbitRadial γ L E (a,t))
    F 0∈e.source ∧ ∃ J D:SpaceTimeModel,HasDerivAt (e ∘ F) J 0 ∧ HasDerivAt K D 0 ∧
      D+chartGamma (coordTensor H.g p) (e (F 0)) J (K 0)=κ • K 0 := by
  dsimp only
  intro hSrc hj₂ hV₂ hR
  let e:=extChartAt STModel p
  let w:=fun t:ℝ => a.1 • E 0 t+a.2 • E 1 t
  let F:=H.originalMarkedOrbitDisk γ E a
  let K:=fun t:ℝ => chartForward p (F t) (H.originalMarkedOrbitRadial γ L E (a,t))
  let j:=fun q:ℝ×ℝ => e (H.actualExpBase (γ q.1,q.2 • w q.1))
  let V:=fun q:ℝ×ℝ => chartForward p (H.actualExpBase (γ q.1,q.2 • w q.1))
    (H.generatorActualTransportEnd ((γ q.1,q.2 • w q.1),L (γ q.1))).2
  have hLine:HasDerivAt (fun t:ℝ => (t,(1:ℝ))) ((1,0):ℝ×ℝ) 0:=(hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 (1:ℝ))
  have hBase(t:ℝ):H.actualExpBase (γ t,(1:ℝ) • w t)=F t:=by rw [one_smul]; rfl
  have hj(t:ℝ):j (t,1)=e (F t):=congrArg e (hBase t)
  have hv(t:ℝ):V (t,1)=K t:=by
    change chartForward p (H.actualExpBase (γ t,(1:ℝ) • w t)) (H.generatorActualTransportEnd ((γ t,(1:ℝ) • w t),L (γ t))).2=_
    rw [one_smul]; rfl
  let J:=fderiv ℝ j (0,1) (1,0)
  let D:=fderiv ℝ V (0,1) (1,0)
  have dJ:HasFDerivAt j (fderiv ℝ j (0,1)) (0,1):=(show DifferentiableAt ℝ j (0,1) from hj₂.differentiableAt (by norm_num)).hasFDerivAt
  have dV:HasFDerivAt V (fderiv ℝ V (0,1)) (0,1):=(show DifferentiableAt ℝ V (0,1) from hV₂.differentiableAt (by norm_num)).hasFDerivAt
  have eq:(fun t:ℝ => (t,(1:ℝ))) 0=((0:ℝ),(1:ℝ)):=rfl
  have h₁:HasDerivAt (fun t:ℝ => j (t,1)) J 0:=dJ.comp_hasDerivAt_of_eq 0 hLine eq
  have h₂:HasDerivAt (fun t:ℝ => V (t,1)) D 0:=dV.comp_hasDerivAt_of_eq 0 hLine eq
  refine ⟨(congrArg (fun q:M => q∈e.source) (hBase 0)).mp hSrc,J,D,
    h₁.congr_of_eventuallyEq (Eventually.of_forall (fun t:ℝ => (hj t).symm)),
    h₂.congr_of_eventuallyEq (Eventually.of_forall (fun t:ℝ => (hv t).symm)),?_⟩
  change D+chartGamma (coordTensor H.g p) (e (F 0)) J (K 0)=κ • K 0
  rw [←hj 0,←hv 0]
  exact hR
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_final_physical_first_flight_time_jet_from_a_selected_true_chart_covariant_ray_rate_without_restricting_the_chart_to_its_axis_point
