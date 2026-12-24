import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_NO_FINITE_ESCAPE_R2
import DOC_ACTUAL_AF_CLOSED_STATIONARY_TAILS
open Set
open scoped Manifold Topology
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
theorem ClassificationInput.other_end_actualAFClosedTails_of_localPhysicalPaths
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (hloc : ∀ p : S, ∃ U : Set S, IsOpen U ∧ p ∈ U ∧ ∃ D : ℝ, 0 ≤ D ∧
      ∀ q ∈ U, ∃ γ : ℝ → S, Continuous γ ∧ γ 0 = q ∧ γ 1 = p ∧
        (∀ s ∈ Ioo (0:ℝ) 1, MDifferentiableAt RModel CutModel γ s) ∧
        ∀ s ∈ Ioo (0:ℝ) 1, H.g ((H.cut.inclusion ∘ γ) s)
          (velocity (H.cut.inclusion ∘ γ) s) (velocity (H.cut.inclusion ∘ γ) s) ≤ D^2/2) :
    ∃ R₁ : ℝ, E.R₀ < R₁ ∧ ∀ R₂ ≥ R₁,
      IsClosed (E.cutChart '' {u : SpaceModel | R₂ ≤ ‖u‖}) := by
  let _ : T2Space M := H.hausdorff
  let _ : T2Space S := H.cut.embedding.t2Space
  obtain ⟨R₁,hR₁,hEsc⟩ := H.other_end_actualAFTail_noEscape E
  refine ⟨R₁,hR₁,?_⟩
  intro R₂ hR₂
  let T := E.cutChart '' {u : SpaceModel | R₂ ≤ ‖u‖}
  have hR₀ : E.R₀ < R₂ := hR₁.trans_le hR₂
  change IsClosed T
  apply isClosed_of_closure_subset
  intro p hp
  by_contra hpT
  obtain ⟨U,hU,hpU,D,hD,hpaths⟩ := hloc p
  let A := E.cutChart '' {u : SpaceModel | R₂ ≤ ‖u‖ ∧ ‖u‖ ≤ R₂+D}
  have hA : IsClosed A := (H.other_end_actualAFAnnulus_compactImages E (B:=R₂+D) hR₀).1.isClosed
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

theorem ClassificationInput.other_end_actual_arbitrary_marking_far_tails_are_closed
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion) :
    ∃ R₁ : ℝ, E.R₀ < R₁ ∧ ∀ R₂ ≥ R₁,
      IsClosed (E.cutChart '' {u : SpaceModel | R₂ ≤ ‖u‖}) := by
  apply H.other_end_actualAFClosedTails_of_localPhysicalPaths E
  intro p
  obtain ⟨ρ,C,hρ,hC,hB,hQ⟩ := H.actualLocalCut_compactQuadBound p
  exact H.actualLocalCut_paths_of_quadBound p ρ C hρ hC hB hQ

end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actualAFClosedTails_of_localPhysicalPaths
#print axioms EMClassification.ClassificationInput.other_end_actual_arbitrary_marking_far_tails_are_closed