import integration_tod3.RestActualOriginalHarmonicOrbitLabel
import DOC_ACTUAL_FAR_END_ORBIT_EXHAUSTION
import DOC_ACTUAL_AF_CLOSED_STATIONARY_TAILS
import DOC_ACTUAL_CUT_CLOSED_ORBIT_IMAGE
import DOC_ACTUAL_FAR_ORBIT_TAIL_PATH_CONNECTED

/-! Genuine old closed-radius tails in the stationary orbit space.
They come from the physically closed original cut and stationary tube,
not from an abstract properness assumption about the new radius. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Tod4 ChartCovariance
open scoped Topology ContDiff Manifold NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
 
theorem rest_mass_actual_original_closed_tails_in_same_orbit
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃ R₀ : ℝ,H.R<R₀ ∧ ∀ R≥R₀,
      IsClosed (H.actualTailQuotient '' {u : H.FarLabel|R≤‖u.val‖}) := by
  have hR : 0<H.R := H.selectedEnd.R₀_pos.trans H.beyond_original_radius
  obtain ⟨x,hx⟩ := (actualFarSpatialTail_pathConnected H.R hR.le).nonempty
  obtain ⟨R₀,_,C⟩ := H.actualAFClosedTails_andStationaryTubes x hx
  let T := max R₀ (H.R+1)
  have hT : H.R<T := (lt_add_one _).trans_le (le_max_right _ _)
  refine ⟨T,hT,fun r hr=>?_⟩
  let L := H.selectedEnd.cutChart '' {u : SpaceModel|r≤‖u‖}
  let A : Set H.outside := Subtype.val ⁻¹' (H.cut.inclusion '' L)
  have cls : IsClosed A := (C r ((le_max_left _ _).trans hr)).2.1
  have cut : A⊆H.cutInExterior := by
    rintro z ⟨s,_,hs⟩
    exact ⟨s,hs⟩
  rw [H.actualTailQuotient_closedRadius_image_eq (hT.trans_le hr)]
  exact H.actualCutClosedSet_closedOrbitImage x hx A cls cut

theorem rest_mass_actual_original_orbits_escape_same_physical_compact
    (H : ClassificationInput (M:=M) (S:=S))
    (K : Set (OrbitSpace H.flow H.outside)) (cK : IsCompact K) :
    ∃ R : ℝ,H.R<R ∧ ∀ u : H.FarLabel,R≤‖u.val‖→H.actualTailQuotient u∉K := by
  obtain ⟨T,T0,C⟩ := rest_mass_actual_original_closed_tails_in_same_orbit H
  obtain ⟨R,RT,avoid⟩ := H.actualFarLabels_avoidOrbitCompact_of_closed T C K cK
  refine ⟨R,T0.trans_le RT,?_⟩
  exact avoid

#print axioms rest_mass_actual_original_closed_tails_in_same_orbit
#print axioms rest_mass_actual_original_orbits_escape_same_physical_compact
end
end EMClassification.Tod3.RestHarmonic
