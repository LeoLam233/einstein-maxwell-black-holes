import integration_tod3.RestActualKomarSectionRebase

/-! Choose a single section of the original DOC orbit product and
make its far slice equal the same physical harmonic cut. The
stationary flow, not an independently registered vector field,
still generates the rebased product. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem rest_mass_actual_original_DOC_product_matches_harmonic_section
    (H : ClassificationInput (M:=M) (S:=S))
    (O Tail : Set (OrbitSpace H.flow H.outside)) (Oo : IsOpen O) (sub : Tail⊆O)
    (σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (proj : ∀ q∈O,H.actualOrbitProjection (σ q)=q) (χ : OrbitSpace H.flow H.outside→ℝ) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiffOn CutModel STModel ∞ σ O→ContMDiff CutModel RModel ∞ χ→
    (∀ q∉O,χ=ᶠ[𝓝 q](fun _=>0))→(∀ q∈Tail,χ q=1)→
    ∃ s : (ℝ×OrbitSpace H.flow H.outside)≃H.actualOutsideOpen,
      ContMDiff (RModel.prod CutModel) STModel ∞ s ∧
      ContMDiff STModel (RModel.prod CutModel) ∞ s.symm ∧
      (∀ t q,H.actualOrbitProjection (s (t,q))=q) ∧
      (∀ t q,(s (t,q)).val=H.flow.eval t (s (0,q)).val) ∧
      ∀ q∈Tail,s (0,q)=σ q := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro σC χC χoff χfar
  obtain ⟨t,_,e,ec,ei,co,fl⟩ := H.actualSmoothAffineProduct
  have or : ∀ q∈O,(e (σ q)).2=q := by
    intro q hq
    rw [co,proj q hq]
  obtain ⟨s,sc,si,or',clk,keep⟩ := rest_mass_actual_komar_section_matches_same_harmonic_cut
    e ec ei σ O Tail Oo sub σC or χ χC χoff χfar
  refine ⟨s,sc,si,?_,?_,keep⟩
  · intro t q
    exact (congrArg Prod.snd (co (s (t,q)))).symm.trans (or' t q)
  · intro t q
    let w := (e (s (0,q))).1
    have F (r : ℝ) : e (s (r,q))=(r+w,q) := Prod.ext (clk r q) (or' r q)
    have V (r : ℝ) : (s (r,q)).val=H.flow.eval (r+w) (e.symm (0,q)).val := by
      rw [←fl (r+w) q,←F r,e.symm_apply_apply]
    rw [V t,V 0,zero_add,←H.flow.add]

#print axioms rest_mass_actual_original_DOC_product_matches_harmonic_section
end
end EMClassification.Tod3.RestHarmonic
