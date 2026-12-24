import C30RTod5TheSameActualReflectedFiniteGraphHasIntegrablePhysicalWeakFluxAndSourceOnEveryOneOfItsGenuineSignedRoomsR4

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

/-- The compactly supported weak problem on the actual signed room
uses exactly the odd extension of the given positive physical graph.
The three native flux inputs and the actual time-source input are
integrable on the same room, and the weak equation has no interface
measure. No graph or lapse is chosen a second time. -/
theorem c30rTod5_the_same_true_finite_odd_extension_has_its_original_full_signed_weak_equation_and_all_local_integrable_fluxes
    (G:Cov2)(O K:Set SpaceModel)(Oo:IsOpen O)(Kc:IsCompact K)(KO:K⊆O)
    (Oinv:MapsTo actualGraphFaceReflect O O)(Kinv:MapsTo actualGraphFaceReflect K K)
    (b:SpaceModel→ℝ)(b₀:∀x,x 0=0→b x=0)
    (bD:∀x∈O,0<x 0→DifferentiableAt ℝ b x)
    (metrics:∀x∈O,x 0≠0→
      let J:=actualGraphOddJet b x
      (∀ᶠ L in 𝓝 J,IsUnit (G (actualGraphFaceJetSpacetime L)).det ∧
        actualGraphFaceMetricPull G (actualGraphFaceJetSpacetime (actualGraphFaceJetReflect L))=
          G (actualGraphFaceJetSpacetime (actualGraphFaceJetReflect L))) ∧
      ∀i:Ix4,DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux G i) J ∧
        DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux G i) (actualGraphFaceJetReflect J))
    (A:ℝ)(A0:0≤A)
    (smoothF:∀i:Ix3,ContinuousOn (fun x=>actualGraphVerticalFrozenJetFlux G i.succ (actualGraphOddJet b x)) (O∩{x:SpaceModel|x 0≠0}))
    (smoothS:ContinuousOn (fun x=>actualGraphVerticalOriginalLowerSource G (actualGraphOddJet b x)) (O∩{x:SpaceModel|x 0≠0}))
    (boundF:∀i:Ix3,∀x∈K,x 0≠0→|actualGraphVerticalFrozenJetFlux G i.succ (actualGraphOddJet b x)|≤A)
    (boundS:∀x∈K,x 0≠0→|actualGraphVerticalOriginalLowerSource G (actualGraphOddJet b x)|≤A)
    (half:∀φ:SpaceModel→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      tsupport φ⊆O∩actualGraphFaceHalf→
      (∫x,stationaryGraphWeakIntegrand
        (fun x i=>actualGraphVerticalFrozenJetFlux G i.succ (actualGraphFullJetDisplay b x))
        (actualGraphVerticalOriginalLowerSource G∘actualGraphFullJetDisplay b) φ x)=0):
    let u:=actualGraphOddExtension b
    let F:=fun i:Ix3=>actualGraphVerticalFrozenJetFlux G i.succ
    let S:=actualGraphVerticalOriginalLowerSource G
    (∀i,IntegrableOn (fun x=>F i (actualGraphFullJetDisplay u x)) K volume) ∧
    IntegrableOn (fun x=>S (actualGraphFullJetDisplay u x)) K volume ∧
    ∀φ:SpaceModel→ℝ,ContDiff ℝ ∞ φ→tsupport φ⊆K→
      (∫x,stationaryGraphWeakIntegrand (fun y i=>F i (actualGraphFullJetDisplay u y))
        (fun y=>S (actualGraphFullJetDisplay u y)) φ x)=0:=by
  intro u F S
  have same(x:SpaceModel):actualGraphOddJet b x=actualGraphFullJetDisplay u x:=
    c30rTod5_the_literal_odd_written_jet_is_the_actual_full_first_jet_of_its_own_reflected_height b x
  obtain ⟨f,s,raw,rawS,test⟩:=
    c30rTod5_the_actual_bounded_finite_reflection_jet_and_its_two_smooth_halves_pay_the_native_weak_test_integrability_on_the_same_signed_room
      G O K Oo Kc KO b A A0 smoothF smoothS boundF boundS
  have sr:(actualGraphVerticalOriginalLowerSource G∘actualGraphOddJet b)=
      (fun x=>S (actualGraphFullJetDisplay u x)):=funext (fun x=>congrArg S (same x))
  refine ⟨fun i=>?_,?_,?_⟩
  · simpa only [F,same] using raw i
  · rw [←sr]
    exact rawS
  · intro ψ ψC ψs
    have law:=c30rTod5_the_real_old_half_graphs_own_nonstationary_weak_equation_passes_to_its_true_odd_regular_double
      G O K Kc KO Oinv Kinv b b₀ bD metrics ψ ψC ψs f s (test ψ ψC ψs) half
    rw [sr] at law
    simpa only [F,same] using law

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_finite_odd_extension_has_its_original_full_signed_weak_equation_and_all_local_integrable_fluxes
