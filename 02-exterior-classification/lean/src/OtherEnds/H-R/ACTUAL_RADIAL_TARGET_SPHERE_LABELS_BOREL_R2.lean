import TOD6_OTHER_END_ACTUAL_FAR_CARTESIAN_HIT_UNIFORM_RADIUS_R2
import TOD6_OTHER_END_ACTUAL_CARTESIAN_HIT_BOREL_LOCAL_RECEIPT_R2
import TOD6_OTHER_END_ACTUAL_CLOSED_RADIAL_TARGET_BOREL_R2
open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)}
attribute [local instance] actualPathCoverTopology

/-- No abstract measurability assumption is needed on the ray labels.
The genuine selected sphere rays meeting the truncated original other
end form a Borel set for every stationary time and far cutoff. -/
theorem other_end_actual_radial_target_sphere_labels_are_Borel
    (A : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion) :
    ∃ R₁ ≥ max A.R₀ 1, ∀ r > R₁, ∀ (x₀ : H.outside) {R : ℝ}
      (hR : H.R < R), H.GoodSphere R → ∀ t,
      MeasurableSet (H.otherEndActualHitSphereLabels x₀ hR t
        (A.ι '' {x : SpaceModel | r ≤ ‖x‖})) := by
  obtain ⟨R₁,hR₁,hC⟩ :=
    ActualSphereRay.other_end_actual_original_far_end_hit_in_cartesian_coordinates_uniform A
  refine ⟨R₁,hR₁,?_⟩
  intro r hr x₀ R hR hs t
  let T := A.ι '' {x : SpaceModel | r ≤ ‖x‖}
  have hr₀ : A.R₀ < r := (le_max_left _ _).trans_lt (hR₁.trans_lt hr)
  have hSub : T ⊆ range H.cut.inclusion := by
    rintro p ⟨x,hx,rfl⟩
    exact ⟨A.cutChart x,(A.sameCut (hr₀.trans_le hx)).symm⟩
  apply other_end_actual_hit_labels_borel_if_actual_local_time_read (H:=H)
    (x₀:=x₀) (hR:=hR) (time:=t) hs T (H.other_end_original_closed_radial_target_is_borel A r hr₀)
  intro a ha
  obtain ⟨s,hAdm,hIn⟩ := ha
  obtain ⟨E,ht,ha,k,f,h⟩ := hAdm
  obtain ⟨x,hx,hHit⟩ := hIn
  have hf := h.flight
  rw [←E.end_state] at hf
  have hStart := congrArg Prod.fst (pastPhase_eq (a:=(s,H.sphereState E.time R E.final)) hf)
  have hX : A.ι x = H.coverPoint x₀ E.start := by
    rw [ht,ha] at hStart
    exact hHit.trans hStart
  let b := E.final
  let c := extChartAt LabelPlaneModel b
  let z := c b
  have hb : b ∈ c.source := mem_extChartAt_source b
  have hz : z ∈ c.target := c.map_source hb
  have hh : c.symm z = E.final := c.left_inv hb
  obtain ⟨p,P,τ,X,hτ,hX0,hτC,hXC,hPC,hBeam,hWrite,hEnd,hCols⟩ :=
    hC h hs x (hr.trans_le hx) hX b z hz hh
  have hXfar : A.R₀ < ‖X z‖ := by rw [hX0]; exact hr₀.trans_le hx
  have hRec := h.other_end_actual_cartesian_hit_produces_Borel_local_receipt hs A T hSub τ X
    hτ hτC hXC.continuousAt hXfar hEnd
  simpa only [ht,ha] using hRec

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_radial_target_sphere_labels_are_Borel

