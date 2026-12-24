import RAY_ACTUAL_RELATIVE_BEAM
import TOD6_OTHER_END_ACTUAL_SAME_FLIGHT_READS_PROJECTED_LABEL
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput.ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
  {R : ℝ} {hR : H.R < R} {E : H.ActualSphereRay x₀ hR}
  {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}
attribute [local instance] actualPathCoverTopology

/-- A locally constructed hit time is tested on true nearby geodesic
flights. This converts the implicit-function germ into the exact
Borel admitted original sphere-label test. -/
theorem Shot.other_end_local_cut_time_reads_actual_admitted_labels
    (h : E.Shot E.start s k f) (hs : H.GoodSphere R)
    (τ : ActualEndUnitSphere → ℝ) (hτ : τ E.final = s)
    (hc : ContinuousAt τ E.final)
    (hCut : ∀ᶠ b in 𝓝 E.final,
      H.sphereRayEndpoint R E.time (τ b,b) ∈ range H.cut.inclusion)
    (T : Set M) (hT : T ⊆ range H.cut.inclusion) :
    ∀ᶠ b in 𝓝 E.final,
      b ∈ H.otherEndActualHitSphereLabels x₀ hR E.time T ↔
        H.admittedRay x₀ hR E.time b (τ b) ∧ H.sphereRayEndpoint R E.time (τ b,b) ∈ T := by
  obtain ⟨p,F,hF,_,hNear⟩ := h.hasBeamIn hs
  let J := fun b : ActualEndUnitSphere => (τ b,b.val)
  have hJ : Tendsto J (𝓝 E.final) (𝓝 (s,E.final.val)) := by
    rw [←hτ]
    exact hc.tendsto.prodMk_nhds continuous_subtype_val.continuousAt.tendsto
  filter_upwards [hJ.eventually hNear,hCut] with b hb hCut'
  have hf := (hb b.property).2
  change H.FlightIn H.outside (τ b) (phaseOut p (F (J b))) (H.sphereState E.time R b) at hf
  have he : H.sphereRayEndpoint R E.time (τ b,b) = (phaseOut p (F (J b))).1 :=
    congrArg Prod.fst (pastPhase_eq (a:=(τ b,H.sphereState E.time R b)) hf.forget)
  have hRead : (phaseOut p (F (J b))).1 ∈ range H.cut.inclusion := by
    rw [←he]
    exact hCut'
  exact other_end_same_physical_local_flight_reads_sphere_hit_label hs T hT _ _ _ _ hf hRead

end ClassificationInput.ActualSphereRay
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.other_end_local_cut_time_reads_actual_admitted_labels

