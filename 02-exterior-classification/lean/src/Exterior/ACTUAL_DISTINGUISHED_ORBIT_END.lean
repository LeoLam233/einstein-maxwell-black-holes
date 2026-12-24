import DOC_ACTUAL_FAR_END_ORBIT_EXHAUSTION
import DOC_ACTUAL_FAR_ORBIT_TAIL_PATH_CONNECTED
import DOC_ACTUAL_TOPOLOGICAL_END_NESTED_TAILS_R2
import DOC_ACTUAL_AF_CLOSED_STATIONARY_TAILS
import DOC_ACTUAL_CUT_CLOSED_ORBIT_IMAGE
import Mathlib.Tactic.Linarith

open Set
open scoped Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualDistinguishedOrbitEnd_of_closedFarLabels
    (H : ClassificationInput (M:=M) (S:=S)) (R₀ : ℝ) (hR₀ : H.R ≤ R₀)
    (hclosed : ∀ R ≥ R₀,
      IsClosed (H.actualTailQuotient '' {u : H.FarLabel | R ≤ ‖u.val‖})) :
    ∃ e : TopologicalEnd (OrbitSpace H.flow H.outside),
      IsDistinguishedOrbitEnd H.flow H.outside H.selectedEnd.ι e := by
  let F (R : ℝ) := H.actualTailQuotient '' {u : H.FarLabel | max R R₀ < ‖u.val‖}
  have hp (R : ℝ) : IsPathConnected (F R) :=
    H.actualFarOrbitTail_pathConnected (hR₀.trans (le_max_right _ _))
  have hdec : Antitone F := by
    intro R S hRS q
    rintro ⟨u,hu,rfl⟩
    exact ⟨u,(max_le_max hRS le_rfl).trans_lt hu,rfl⟩
  have havoid (K : {K : Set (OrbitSpace H.flow H.outside) // IsCompact K}) :
      ∃ R, F R ⊆ K.valᶜ := by
    obtain ⟨R,_,hR⟩ := H.actualFarLabels_avoidOrbitCompact_of_closed R₀ hclosed K.val K.property
    refine ⟨R,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact hR u ((le_max_left _ _).trans hu.le)
  obtain ⟨e,he⟩ := actualTopologicalEnd_of_nestedTails F hdec
    (fun R => (hp R).nonempty) (fun R => (hp R).isConnected.isPreconnected) havoid
  refine ⟨e,?_⟩
  intro K
  obtain ⟨R,hR⟩ := he K
  refine ⟨max R R₀,?_⟩
  intro x hx
  let f : H.FarLabel := ⟨x,(hR₀.trans (le_max_right _ _)).trans_lt hx⟩
  let a : H.outside := (H.actualTailCut f).val
  have ha : a.val = H.selectedEnd.ι x := H.actualTailCut_val f
  have haD : H.selectedEnd.ι x ∈ H.outside := ha ▸ a.property
  refine ⟨haD,?_⟩
  have hr : H.actualTailQuotient f ∈ e.side K := hR ⟨f,hx,rfl⟩
  change H.actualOrbitProjection a ∈ e.side K at hr
  change H.actualOrbitProjection ⟨H.selectedEnd.ι x,haD⟩ ∈ e.side K
  have haa : a = (⟨H.selectedEnd.ι x,haD⟩ : H.outside) := Subtype.ext ha
  exact haa ▸ hr


/-- The selected AF end of the original hypothesis determines the
distinguished end of the actual orbit space, without an added end axiom. -/
theorem ClassificationInput.actualDistinguishedOrbitEnd
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃ e : TopologicalEnd (OrbitSpace H.flow H.outside),
      IsDistinguishedOrbitEnd H.flow H.outside H.selectedEnd.ι e := by
  obtain ⟨x,hx⟩ := (actualFarSpatialTail_pathConnected H.R
    (H.selectedEnd.R₀_pos.trans H.beyond_original_radius).le).nonempty
  obtain ⟨R₁,hR₁,h⟩ := H.actualAFClosedTails_andStationaryTubes x hx
  have h₁ : H.R ≤ R₁+1 := hR₁.trans (by linarith)
  apply H.actualDistinguishedOrbitEnd_of_closedFarLabels (R₁+1) h₁
  intro R hR
  have ht : R₁ ≤ R := (show R₁ ≤ R₁+1 by linarith).trans hR
  have hf : H.R < R := hR₁.trans_lt ((lt_add_of_pos_right R₁ zero_lt_one).trans_le hR)
  rw [H.actualTailQuotient_closedRadius_image_eq hf]
  apply H.actualCutClosedSet_closedOrbitImage x hx _ (h R ht).2.1
  rintro z ⟨s,_,hs⟩
  exact ⟨s,hs⟩

end EMClassification

#print axioms EMClassification.ClassificationInput.actualDistinguishedOrbitEnd_of_closedFarLabels
#print axioms EMClassification.ClassificationInput.actualDistinguishedOrbitEnd
