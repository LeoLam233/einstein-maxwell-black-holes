import DOC_ACTUAL_FLOWBOX_SMOOTH_FORWARD
import DOC_ACTUAL_FLOWBOX_LOCAL_INVERSE

open Set
open scoped Manifold Topology ContDiff
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualFlowboxLocal_smoothDomains
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (i : Fin 4)
    (hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0) :
    let L := (actualFlowboxCoordinate i).ker
    let f := H.actualFlowboxLocal x i hi
    ∃ W : Set (ℝ × L), IsOpen W ∧ 0 ∈ W ∧ W ⊆ f.source ∧
      ContDiffOn ℝ ∞ f W ∧
      (∀ a ∈ W, ∃ E : (ℝ × L) ≃L[ℝ] SpaceTimeModel,
        HasFDerivAt f E.toContinuousLinearMap a) ∧
      IsOpen (f '' W) ∧ extChartAt STModel x.val x.val ∈ f '' W ∧
      f '' W ⊆ f.target ∧ ContDiffOn ℝ ∞ f.symm (f '' W) := by
  let L := (actualFlowboxCoordinate i).ker
  let f := H.actualFlowboxLocal x i hi
  let F := H.actualFlowboxMap x i
  have hff : (f : (ℝ × L) → SpaceTimeModel) = F :=
    funext (H.actualFlowboxLocal_apply x i hi)
  obtain ⟨U,hU,hu0,hF⟩ := H.actualFlowboxMap_contDiffOn_top x i
  let D := fderiv ℝ F
  let Q : Set ((ℝ × L) →L[ℝ] SpaceTimeModel) :=
    range (fun E : (ℝ × L) ≃L[ℝ] SpaceTimeModel => E.toContinuousLinearMap)
  have hQ : IsOpen Q := ContinuousLinearEquiv.isOpen
  have hD : ContinuousOn D U := hF.continuousOn_fderiv_of_isOpen hU (by simp)
  let W : Set (ℝ × L) := (U ∩ D ⁻¹' Q) ∩ f.source
  have hW : IsOpen W := (hD.isOpen_inter_preimage hU hQ).inter f.open_source
  have h0Q : D 0 ∈ Q :=
    ⟨H.actualFlowboxChartPivot x i hi,(H.actualFlowboxMap_hasFDerivAt x i hi).2.fderiv.symm⟩
  have hw0 : 0 ∈ W := ⟨⟨hu0,h0Q⟩,H.actualFlowboxLocal_zero_mem_source x i hi⟩
  have hWs : W ⊆ f.source := fun _ ha => ha.2
  have hsm (a : ℝ × L) (ha : a ∈ W) : ContDiffAt ℝ ∞ f a := by
    rw [hff]
    exact hF.contDiffAt (hU.mem_nhds ha.1.1)
  have hder (a : ℝ × L) (ha : a ∈ W) :
      ∃ E : (ℝ × L) ≃L[ℝ] SpaceTimeModel,
        HasFDerivAt f E.toContinuousLinearMap a := by
    have hmem : D a ∈ Q := ha.1.2
    obtain ⟨E,hE⟩ := hmem
    change E.toContinuousLinearMap = fderiv ℝ F a at hE
    have hfA := hF.contDiffAt (hU.mem_nhds ha.1.1)
    have hdA : DifferentiableAt ℝ F a := hfA.differentiableAt (by simp)
    refine ⟨E,?_⟩
    rw [hff,hE]
    exact hdA.hasFDerivAt
  have htarget : f '' W ⊆ f.target := by
    rintro _ ⟨a,ha,rfl⟩
    exact f.map_source (hWs ha)
  refine ⟨W,hW,hw0,hWs,(fun a ha => (hsm a ha).contDiffWithinAt),hder,
    f.isOpen_image_of_subset_source hW hWs,?_,htarget,?_⟩
  · exact ⟨0,hw0,(H.actualFlowboxLocal_apply x i hi 0).trans (H.actualFlowboxMap_zero x i)⟩
  · intro y hy
    have hyt := htarget hy
    obtain ⟨a,ha,hay⟩ := hy
    have hleft : f.symm y = a := by
      rw [← hay]
      exact f.left_inv (hWs ha)
    obtain ⟨E,hE⟩ := hder a ha
    have hd' : HasFDerivAt f E.toContinuousLinearMap (f.symm y) := by
      rw [hleft]
      exact hE
    have hs' : ContDiffAt ℝ ∞ f (f.symm y) := by
      rw [hleft]
      exact hsm a ha
    exact (f.contDiffAt_symm hyt hd' hs').contDiffWithinAt
end EMClassification

#print axioms EMClassification.ClassificationInput.actualFlowboxLocal_smoothDomains
