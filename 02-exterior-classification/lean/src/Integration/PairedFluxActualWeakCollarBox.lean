import integration_tod3.SpinActualNativeCollarFTC

/-! Product Fubini assembles the same weak line divergence densities
on a compact physical box. No differentiability of the flux across
an interior max interface is used in this theorem. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter MeasureTheory SpinCompactness SpinClifford
open scoped Topology BigOperators
noncomputable section

theorem actualWeakCollarBox_from_line_faces
    (W D : Fin 3→CubePoint→ℝ) (l u k v a b : ℝ)
    (edges₁ : ∀ y z,W 0 ((u,y),z)=W 0 ((l,y),z))
    (edges₂ : ∀ x z,W 1 ((x,v),z)=W 1 ((x,k),z))
    (V₁ : ∀ y z,(∫ t,D 0 ((t,y),z) ∂actualSpinRectMeasure l u)=W 0 ((u,y),z)-W 0 ((l,y),z))
    (V₂ : ∀ x z,(∫ t,D 1 ((x,t),z) ∂actualSpinRectMeasure k v)=W 1 ((x,v),z)-W 1 ((x,k),z))
    (V₃ : ∀ q : ℝ×ℝ,(∫ t,D 2 (q,t) ∂actualSpinRectMeasure a b)=W 2 (q,b)-W 2 (q,a))
    (I : ∀ i,Integrable (D i) (((actualSpinRectMeasure l u).prod (actualSpinRectMeasure k v)).prod
      (actualSpinRectMeasure a b)))
    (J : ∀ i z,Integrable (fun q : ℝ×ℝ=>D i (q,z)) ((actualSpinRectMeasure l u).prod
      (actualSpinRectMeasure k v)))
    (K : ∀ s,Integrable (fun q : ℝ×ℝ=>W 2 (q,s)) ((actualSpinRectMeasure l u).prod
      (actualSpinRectMeasure k v))) :
    let μ := (actualSpinRectMeasure l u).prod (actualSpinRectMeasure k v)
    let ν := actualSpinRectMeasure a b
    (∫ p,∑ i,D i p ∂μ.prod ν)=
      (∫ q,W 2 (q,b) ∂μ)-(∫ q,W 2 (q,a) ∂μ) := by
  dsimp only
  let μ₁ := actualSpinRectMeasure l u
  let μ₂ := actualSpinRectMeasure k v
  let ν := actualSpinRectMeasure a b
  let μ := μ₁.prod μ₂
  have VX (y z : ℝ) : (∫ t,D 0 ((t,y),z) ∂μ₁)=0 := by
    change (∫ t,D 0 ((t,y),z) ∂actualSpinRectMeasure l u)=0
    rw [V₁,edges₁,sub_self]
  have VY (x z : ℝ) : (∫ t,D 1 ((x,t),z) ∂μ₂)=0 := by
    change (∫ t,D 1 ((x,t),z) ∂actualSpinRectMeasure k v)=0
    rw [V₂,edges₂,sub_self]
  have zero₁ : (∫ p,D 0 p ∂μ.prod ν)=0 := by
    rw [integral_prod_symm _ (I 0)]
    have E (z : ℝ) : (∫ q : ℝ×ℝ,D 0 (q,z) ∂μ)=0 := by
      rw [integral_prod_symm (fun q : ℝ×ℝ=>D 0 (q,z)) (J 0 z)]
      change (∫ y,∫ t,D 0 ((t,y),z) ∂μ₁ ∂μ₂)=_
      simp_rw [VX]
      exact integral_zero _ _
    change (∫ z,∫ q : ℝ×ℝ,D 0 (q,z) ∂μ ∂ν)=0
    simp_rw [E]
    exact integral_zero _ _
  have zero₂ : (∫ p,D 1 p ∂μ.prod ν)=0 := by
    rw [integral_prod_symm _ (I 1)]
    have E (z : ℝ) : (∫ q : ℝ×ℝ,D 1 (q,z) ∂μ)=0 := by
      rw [integral_prod (fun q : ℝ×ℝ=>D 1 (q,z)) (J 1 z)]
      change (∫ x,∫ t,D 1 ((x,t),z) ∂μ₂ ∂μ₁)=_
      simp_rw [VY]
      exact integral_zero _ _
    change (∫ z,∫ q : ℝ×ℝ,D 1 (q,z) ∂μ ∂ν)=0
    simp_rw [E]
    exact integral_zero _ _
  have boundary : (∫ p,D 2 p ∂μ.prod ν)=(∫ q,W 2 (q,b) ∂μ)-(∫ q,W 2 (q,a) ∂μ) := by
    rw [integral_prod _ (I 2)]
    simp_rw [V₃]
    exact integral_sub (K b) (K a)
  change (∫ p,∑ i,D i p ∂μ.prod ν)=_
  rw [integral_finsetSum _ (fun i _=>I i)]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change (∫ p,D 0 p ∂μ.prod ν)+((∫ p,D 1 p ∂μ.prod ν)+(∫ p,D 2 p ∂μ.prod ν))=_
  rw [zero₁,zero₂,zero_add,zero_add,boundary]

#print axioms actualWeakCollarBox_from_line_faces
end
end EMClassification.Tod3.SwitchedFlux
