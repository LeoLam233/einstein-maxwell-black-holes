import DOC_ACTUAL_AF_NO_ESCAPE_R3
import DOC_SET_GEOMETRY_R2

open Set
open scoped Manifold ContDiff Topology
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualAFClosedTails_of_localPhysicalPaths
    (H : ClassificationInput (M:=M) (S:=S))
    (hloc : ∀ p : S, ∃ U : Set S, IsOpen U ∧ p ∈ U ∧ ∃ D : ℝ, 0 ≤ D ∧
      ∀ q ∈ U, ∃ γ : ℝ → S, Continuous γ ∧ γ 0 = q ∧ γ 1 = p ∧
        (∀ s ∈ Ioo (0:ℝ) 1, MDifferentiableAt RModel CutModel γ s) ∧
        ∀ s ∈ Ioo (0:ℝ) 1, H.g ((H.cut.inclusion ∘ γ) s)
          (velocity (H.cut.inclusion ∘ γ) s) (velocity (H.cut.inclusion ∘ γ) s) ≤ D^2/2) :
    ∃ R₁ : ℝ, H.R ≤ R₁ ∧ ∀ R₂ ≥ R₁,
      IsClosed (H.selectedEnd.cutChart '' {u : SpaceModel | R₂ ≤ ‖u‖}) := by
  let _ : T2Space M := H.hausdorff
  let _ : T2Space S := H.cut.embedding.t2Space
  obtain ⟨R₁,hR₁,hEsc⟩ := H.actualAFTail_noEscape
  refine ⟨R₁,hR₁,?_⟩
  intro R₂ hR₂
  let E := H.selectedEnd
  let T := E.cutChart '' {u : SpaceModel | R₂ ≤ ‖u‖}
  have hR₀ : E.R₀ < R₂ := H.beyond_original_radius.trans_le (hR₁.trans hR₂)
  change IsClosed T
  apply isClosed_of_closure_subset
  intro p hp
  by_contra hpT
  obtain ⟨U,hU,hpU,D,hD,hpaths⟩ := hloc p
  let A := E.cutChart '' {u : SpaceModel | R₂ ≤ ‖u‖ ∧ ‖u‖ ≤ R₂+D}
  have hA : IsClosed A := (H.actualAFAnnulus_compactImages (B:=R₂+D) hR₀).1.isClosed
  have hsub : T ∩ U ⊆ A := by
    intro q hq
    rcases hq with ⟨⟨u,hu,hqu⟩,hqU⟩
    have huR : R₂ ≤ ‖u‖ := hu
    have hu₀ : E.R₀ < ‖u‖ := hR₀.trans_le huR
    refine ⟨u,⟨huR,?_⟩,hqu⟩
    by_contra! hfar
    obtain ⟨γ,hγ,hγ0,hγ1,hdiff,hspeed⟩ := hpaths q hqU
    have hs : γ 0 ∈ E.site := by
      rw [hγ0,←hqu]
      exact E.chartTo hu₀
    have hrad : E.cutChartInverse (γ 0) = u := by
      rw [hγ0,←hqu]
      exact E.chartLeft hu₀
    have hm := hEsc R₂ hR₂ γ D hγ hD hdiff hspeed hs (by rw [hrad]; exact hfar)
      (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
    exact hpT (hγ1 ▸ hm)
  have hc : p ∈ closure (T ∩ U) := by
    apply mem_closure_iff_nhds.mpr
    intro W hW
    obtain ⟨q,hq,hqT⟩ := mem_closure_iff_nhds.mp hp (W ∩ U)
      (Filter.inter_mem hW (hU.mem_nhds hpU))
    exact ⟨q,hq.1,hqT,hq.2⟩
  obtain ⟨u,hu,he⟩ := closure_minimal hsub hA hc
  exact hpT ⟨u,hu.1,he⟩

/-- Closedness is transported through the actual cut embedding only
in the actual exterior. The entire ambient cut range need not be closed. -/
theorem ClassificationInput.actualCutClosedImage_closedInOutside
    (H : ClassificationInput (M:=M) (S:=S))
    (T : Set S) (hT : IsClosed T) :
    IsClosed ((Subtype.val : H.outside → M) ⁻¹' (H.cut.inclusion '' T)) := by
  let j := H.cut.inclusion
  let U : Set H.outside := Subtype.val ⁻¹' (j '' T)
  change IsClosed U
  apply isClosed_of_closure_subset
  intro x hx
  have hc : x.val ∈ closure (j '' T) := by
    have hu : U ⊆ (Subtype.val : H.outside → M) ⁻¹' closure (j '' T) :=
      fun _ hz => subset_closure hz
    exact closure_minimal hu (isClosed_closure.preimage continuous_subtype_val) hx
  have himage : j '' T ⊆ range j := by
    rintro _ ⟨s,_,rfl⟩
    exact ⟨s,rfl⟩
  have hr : x.val ∈ closure (range j) := closure_mono himage hc
  have hcut : x ∈ H.cutInExterior := by
    rw [H.cutInExterior_eq_closed_pullback]
    exact hr
  obtain ⟨s,hs⟩ : x.val ∈ range j := hcut
  have hsC : s ∈ closure T := by
    rw [H.cut.embedding.closure_eq_preimage_closure_image]
    change j s ∈ closure (j '' T)
    exact hs.symm ▸ hc
  rw [hT.closure_eq] at hsC
  exact ⟨s,hsC,hs⟩

end EMClassification

#print axioms EMClassification.ClassificationInput.actualAFClosedTails_of_localPhysicalPaths
#print axioms EMClassification.ClassificationInput.actualCutClosedImage_closedInOutside
