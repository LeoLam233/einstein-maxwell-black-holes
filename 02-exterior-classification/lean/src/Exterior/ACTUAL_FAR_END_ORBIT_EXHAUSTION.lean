import DOC_ACTUAL_TAIL_QUOTIENT_OPEN_R2
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Set Topology
open scoped Manifold

namespace EMClassification

/-- A decreasing family of closed tails with empty total intersection
eventually misses each compact set. The threshold can be enlarged. -/
theorem actualClosedTail_avoidsCompact {X : Type*} [TopologicalSpace X]
    (F : ℝ → Set X) (hF : ∀ R, IsClosed (F R)) (hdec : Antitone F)
    (hempty : ∀ x : X, ∃ R, x ∉ F R) (K : Set X) (hK : IsCompact K)
    (R₀ : ℝ) : ∃ R ≥ R₀, K ∩ F R = ∅ := by
  classical
  have hcover : K ⊆ ⋃ R : ℝ, (F R)ᶜ := by
    intro x _
    obtain ⟨R,hx⟩ := hempty x
    exact mem_iUnion.mpr ⟨R,hx⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun R : ℝ => (F R)ᶜ)
    (fun R => (hF R).isOpen_compl) hcover
  have hbound (t : Finset ℝ) : ∃ R ≥ R₀, ∀ r ∈ t, r ≤ R := by
    induction t using Finset.induction_on with
    | empty => exact ⟨R₀,le_rfl,by simp⟩
    | @insert a t ha ih =>
      obtain ⟨R,hR,ht⟩ := ih
      refine ⟨max a R,hR.trans (le_max_right _ _),?_⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact le_max_left _ _
      · exact (ht r hr).trans (le_max_right _ _)
  obtain ⟨R,hR,hmax⟩ := hbound s
  refine ⟨R,hR,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨r,hr,hxr⟩ := mem_iUnion₂.mp (hs hx.1)
    exact (hxr (hdec (hmax r hr) hx.2)).elim
  · intro hx
    exact False.elim hx

end EMClassification

namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The two far closed tail readings are literally the same quotient
subset: one uses the selected coordinates, the other the original cut. -/
theorem ClassificationInput.actualTailQuotient_closedRadius_image_eq
    (H : ClassificationInput (M:=M) (S:=S)) {R : ℝ} (hR : H.R < R) :
    H.actualTailQuotient '' {u : H.FarLabel | R ≤ ‖u.val‖} =
      H.actualOrbitProjection '' ((Subtype.val : H.outside → M) ⁻¹'
        (H.cut.inclusion '' (H.selectedEnd.cutChart '' {u : SpaceModel | R ≤ ‖u‖}))) := by
  ext q
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨(H.actualTailCut u).val,?_,rfl⟩
    refine ⟨H.selectedEnd.cutChart u.val,⟨u.val,hu,rfl⟩,?_⟩
    calc
      H.cut.inclusion (H.selectedEnd.cutChart u.val) = H.selectedEnd.ι u.val :=
        (H.selectedEnd.sameCut (H.beyond_original_radius.trans u.property)).symm
      _ = _ := (H.actualTailCut_val u).symm
  · rintro ⟨z,⟨s,⟨u,hu,hus⟩,hsz⟩,rfl⟩
    have huR : H.R < ‖u‖ := hR.trans_le hu
    let f : H.FarLabel := ⟨u,huR⟩
    have hval : (H.actualTailCut f).val.val = z.val := by
      calc
        _ = H.selectedEnd.ι u := H.actualTailCut_val f
        _ = H.cut.inclusion (H.selectedEnd.cutChart u) :=
          H.selectedEnd.sameCut (H.beyond_original_radius.trans huR)
        _ = z.val := (congrArg H.cut.inclusion hus).trans hsz
    refine ⟨f,hu,?_⟩
    exact congrArg H.actualOrbitProjection (Subtype.ext hval)

end EMClassification

namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Proper escape of the original far labels into the original quotient,
once the same far closed tails have been shown closed there. -/
theorem ClassificationInput.actualFarLabels_avoidOrbitCompact_of_closed
    (H : ClassificationInput (M:=M) (S:=S)) (R₀ : ℝ)
    (hclosed : ∀ R ≥ R₀,
      IsClosed (H.actualTailQuotient '' {u : H.FarLabel | R ≤ ‖u.val‖}))
    (K : Set (OrbitSpace H.flow H.outside)) (hK : IsCompact K) :
    ∃ R ≥ R₀, ∀ u : H.FarLabel, R ≤ ‖u.val‖ → H.actualTailQuotient u ∉ K := by
  let F (R : ℝ) := H.actualTailQuotient '' {u : H.FarLabel | max R R₀ ≤ ‖u.val‖}
  have hF (R : ℝ) : IsClosed (F R) := hclosed _ (le_max_right _ _)
  have hdec : Antitone F := by
    intro R S hRS q
    rintro ⟨u,hu,rfl⟩
    exact ⟨u,(max_le_max hRS le_rfl).trans hu,rfl⟩
  have hempty (q : OrbitSpace H.flow H.outside) : ∃ R : ℝ, q ∉ F R := by
    by_cases hq : q ∈ range H.actualTailQuotient
    · obtain ⟨u,hu⟩ := hq
      refine ⟨‖u.val‖+1,?_⟩
      rintro ⟨v,hv,hvQ⟩
      have hvu : v = u := H.actualTailQuotient_openEmbedding.injective (hvQ.trans hu.symm)
      subst v
      have hbad : ‖u.val‖+1 ≤ ‖u.val‖ := (le_max_left _ _).trans hv
      linarith
    · exact ⟨R₀,fun ⟨u,_,hu⟩ => hq ⟨u,hu⟩⟩
  obtain ⟨R,hR,havoid⟩ := actualClosedTail_avoidsCompact F hF hdec hempty K hK R₀
  refine ⟨R,hR,?_⟩
  intro u hu hKmem
  have hf : H.actualTailQuotient u ∈ F R := ⟨u,max_le hu (hR.trans hu),rfl⟩
  have hn : H.actualTailQuotient u ∈ K ∩ F R := ⟨hKmem,hf⟩
  rw [havoid] at hn
  exact hn

end EMClassification

#print axioms EMClassification.actualClosedTail_avoidsCompact
#print axioms EMClassification.ClassificationInput.actualTailQuotient_closedRadius_image_eq
#print axioms EMClassification.ClassificationInput.actualFarLabels_avoidOrbitCompact_of_closed
