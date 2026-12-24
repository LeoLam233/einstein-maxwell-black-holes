import RAY_ACTUAL_RELATIVE_BEAM
import RAY_ACTUAL_FLIGHT_IN_CAUSAL_R3
import RAY_ACTUAL_BOUNDARY_REACH_LABEL
import RAY_ACTUAL_SPHERE_FUTURE_R2
import RAY_ACTUAL_PHYSICAL_CUT_R3
import DOC_ACTUAL_CAUSAL_PIECE_ENDPOINT_NE

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
noncomputable section

variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {time s t : ℝ} {a : ActualEndUnitSphere}
    {p : M} {k l : SpaceTimeModel} {v : M × SpaceTimeModel}

theorem FlightIn.not_strictly_longer (h : H.FlightIn H.outside t (p,k) v)
    (h' : H.Flight s (p,l) v) (he : H.flightEnergy v = 0) (hv : H.flightDirection v < 0) :
    ¬ s < t := by
  intro hst
  let _ : T2Space M := H.hausdorff
  obtain ⟨ht,c,h₀,h₁,hc,hD⟩ := h
  have hs := h'.1
  have hq : t-s ∈ Icc (0:ℝ) t := ⟨sub_nonneg.mpr hst.le,sub_le_self _ hs⟩
  have hsuf := (subFlightIn_suffix hc hD hq).forget
  rw [sub_sub_cancel,h₁] at hsuf
  have hPoint : (c (t-s)).1 = p := congrArg Prod.fst (hsuf.left h')
  have hF := future_null_on_flight hc ht (show H.flightEnergy (c t) = 0 by rwa [h₁])
    (show H.flightDirection (c t) < 0 by rwa [h₁])
  have hloop := geodesic_piece_of_subinterval hc hD hF (left_mem_Icc.mpr ht) hq
    (sub_pos.mpr hst)
  have hne := actualRelativeCausalPiece_endpoint_ne H.g H.timeDirection H.outside
    H.globally_hyperbolic.1 hloop
  exact hne (Subtype.ext ((congrArg Prod.fst h₀).trans hPoint.symm))

theorem FlightIn.same_duration (h : H.FlightIn H.outside s (p,k) v)
    (h' : H.FlightIn H.outside t (p,l) v)
    (he : H.flightEnergy v = 0) (hv : H.flightDirection v < 0) : s = t :=
  le_antisymm (le_of_not_gt (h.not_strictly_longer h'.forget he hv))
    (le_of_not_gt (h'.not_strictly_longer h.forget he hv))

theorem ActualSphereRay.Shot.flightIn {E : H.ActualSphereRay x₀ hR}
    {x : actualPathClassCover x₀} {f : PhaseMap M} (h : E.Shot x s k f) :
    H.FlightIn H.outside s (H.coverPoint x₀ x,k) E.terminalPhase := by
  obtain ⟨p,q,F,hp,hq,hF,he⟩ := h.hasGermIn
  have ht := hF.flight.self_of_nhds.2
  rw [he,phaseOut_in p hp,phaseOut_in q hq] at ht
  exact ht

theorem FlightIn.admitted_at_boundary (hs : H.GoodSphere R) (hs₀ : 0 < s)
    (hf : H.FlightIn H.outside s (p,k) (H.sphereState time R a))
    (hp : p ∈ H.raySheet hR time) : H.admittedRay x₀ hR time a s := by
  have hnull : H.flightEnergy (H.sphereState time R a) = 0 := hs.state_null a time
  have hfuture : H.flightDirection (H.sphereState time R a) < 0 := (hs.state_future a time).2
  have hpiece := hf.causal_piece hs₀ hnull hfuture
  have htarget : (⟨(H.sphereState time R a).1,hf.end_mem.2⟩ : H.outside) =
      H.sphereAt hR time a := by
    apply Subtype.ext
    exact congrArg (H.flow.eval time) (H.actualSphereChart_val hR a).symm
  rw [htarget] at hpiece
  obtain ⟨E,hE,htime,hlabel⟩ := H.actualSphereRay_of_boundary_reach x₀ hp a
    (Relation.ReflTransGen.single hpiece)
  obtain ⟨d,l,f,h⟩ := E.can_shoot hs
  have hg := h.flightIn
  change H.FlightIn H.outside d (H.coverPoint x₀ E.start,l)
    (H.coverPoint x₀ E.finish,E.endTangent) at hg
  rw [hE,← E.end_state,htime,hlabel] at hg
  have hd := hg.same_duration hf hnull hfuture
  exact ⟨E,htime,hlabel,l,f,hd ▸ h⟩

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.FlightIn.not_strictly_longer
#print axioms EMClassification.ClassificationInput.FlightIn.same_duration
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.flightIn
#print axioms EMClassification.ClassificationInput.FlightIn.admitted_at_boundary
