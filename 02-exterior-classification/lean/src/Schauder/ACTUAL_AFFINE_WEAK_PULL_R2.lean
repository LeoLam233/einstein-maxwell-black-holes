import TOD4_SCHAUDER_ACTUAL_AFFINE_VOLUME_R2
import integration_tod3.StationaryActualSpatialReflection
import integration_tod3.SpinActualWeakDerivative

/-! Transform a *tested* weak derivative through the same affine
map as the normalized principal matrix, including the actual
pullback of compact support and the signed derivative. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_affine_same_test_direction
    (z : SpaceModel) (E : SpaceModel≃L[ℝ]SpaceModel)
    (Ω : Opens SpaceModel) (φ : SpaceModel→ℝ)
    (p : SmoothLocalTest ⟨(actualGraphSchauderAffine z E)⁻¹' Ω,
      Ω.isOpen.preimage (actualGraphSchauderAffine z E).continuous⟩ φ)
    (v : SpaceModel) :
    let f := actualGraphSchauderAffine z E
    let ψ := φ ∘ f.symm
    SmoothLocalTest Ω ψ ∧
    (∀ y,ψ (f y)=φ y) ∧
    ∀ y,chartDirectional (E v) ψ (f y)=chartDirectional v φ y := by
  intro f ψ
  let L := E.symm.toContinuousLinearMap
  have e (x : SpaceModel) : f.symm x=L (x-z) := by
    change E.symm (-z+x)=E.symm (x-z)
    congr 1
    abel
  have sm : ContDiff ℝ ∞ f.symm := by
    have e' : (f.symm : SpaceModel→SpaceModel)=fun x=>L (x-z) := funext e
    rw [e']
    exact L.contDiff.comp (contDiff_id.sub contDiff_const)
  have s : tsupport ψ⊆f '' tsupport φ := by
    apply closure_minimal _ ((f.isClosedMap _ (isClosed_tsupport φ)))
    intro x hx
    have h' : f.symm x∈tsupport φ := subset_tsupport φ hx
    exact ⟨f.symm x,h',f.apply_symm_apply x⟩
  have K : HasCompactSupport ψ := (p.2.1.image f.continuous).of_isClosed_subset isClosed_closure s
  have I : tsupport ψ⊆Ω := by
    intro x hx
    rcases s hx with ⟨y,hy,hxy⟩
    rw [←hxy]
    exact p.2.2 hy
  refine ⟨⟨p.1.comp sm,K,I⟩,fun y=>congrArg φ (f.symm_apply_apply y),?_⟩
  intro y
  have d : HasFDerivAt f.symm L (f y) := by
    have e' : (f.symm : SpaceModel→SpaceModel)=fun x=>L (x-z) := funext e
    rw [e']
    exact L.hasFDerivAt.comp (f y) ((hasFDerivAt_id (f y)).sub_const z)
  have D := ((p.1.differentiable (by simp) (f.symm (f y))).hasFDerivAt.comp (f y) d).fderiv
  unfold chartDirectional ψ
  rw [D,ContinuousLinearMap.comp_apply,f.symm_apply_apply]
  change fderiv ℝ φ y (E.symm (E v))=fderiv ℝ φ y v
  rw [E.symm_apply_apply]

theorem actualGraph_affine_pullback_tested_weak
    (z : SpaceModel) (E : SpaceModel≃L[ℝ]SpaceModel)
    (Ω : Opens SpaceModel) (u w : SpaceModel→ℝ) (v : SpaceModel)
    (H : TestedWeakDerivative volume Ω (E v) u w) :
    let a := actualGraphSchauderAffine z E
    let Ω' : Opens SpaceModel := ⟨a⁻¹' Ω,Ω.isOpen.preimage a.continuous⟩
    TestedWeakDerivative volume Ω' v (u∘a) (w∘a) := by
  intro a Ω' φ hφ
  let ψ := φ∘a.symm
  obtain ⟨p,h₀,h₁⟩ := actualGraph_affine_same_test_direction z E Ω φ hφ v
  have l (x : SpaceModel) : φ x*(w∘a) x=ψ (a x)*w (a x) := by
    have J : ψ (a x)=φ x := h₀ x
    change φ x*w (a x)=_
    rw [J]
  have r (x : SpaceModel) :
      chartDirectional v φ x*(u∘a) x=chartDirectional (E v) ψ (a x)*u (a x) := by rw [h₁]; rfl
  simp_rw [l,r]
  rw [actualGraph_affine_integral_exact z E (fun x=>ψ x*w x),
    actualGraph_affine_integral_exact z E (fun x=>chartDirectional (E v) ψ x*u x),H ψ p]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_affine_same_test_direction
#print axioms EMClassification.Tod4.actualGraph_affine_pullback_tested_weak
