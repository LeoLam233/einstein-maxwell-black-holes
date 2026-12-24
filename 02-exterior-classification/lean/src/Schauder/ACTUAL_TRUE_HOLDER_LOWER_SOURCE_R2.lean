import TOD4_SCHAUDER_ACTUAL_HOLDER_SCALAR_ARITHMETIC_R2
import TOD4_SCHAUDER_ACTUAL_CUTOFF_THREE_HOLDER_R2
import TOD4_SCHAUDER_ACTUAL_CUTOFF_SAME_EQUATION_R3

/-! The lower source in Δ(ηu)=H+B:D²(ηu) has a finite
global Hölder price, produced from the true fixed cutoff,
coefficient, graph and original shifted source. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_fixed_cutoff_support_of_true_lower_source
    (η u g : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ)
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) :
    tsupport (actualGraphCutSchauderH η u g v A)⊆tsupport η := by
  apply closure_minimal _ (isClosed_tsupport η)
  intro x hx
  by_contra q
  have z : η x=0 := image_eq_zero_of_notMem_tsupport q
  have d (i : Ix3) : chartDirectional (endUnitAxis i) η x=0 := by
    rw [chartDirectional,fderiv_of_notMem_tsupport ℝ q]
    rfl
  have dd (i j : Ix3) : chartDirectional (endUnitAxis i) (chartDirectional (endUnitAxis j) η) x=0 := by
    have sq : tsupport (chartDirectional (endUnitAxis j) η)⊆tsupport η := by
      apply closure_minimal _ (isClosed_tsupport η)
      intro y hy
      by_contra h
      exact hy (by rw [chartDirectional,fderiv_of_notMem_tsupport ℝ h]; rfl)
    rw [chartDirectional,fderiv_of_notMem_tsupport ℝ (fun y=>q (sq y))]
    rfl
  exact hx (by simp only [actualGraphCutSchauderH,z,d,dd,mul_zero,zero_mul,Finset.sum_const_zero,add_zero])

theorem actualGraph_actual_cutoff_produces_Holder_lower_source
    (Ω : Opens SpaceModel) (η u g : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ)
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (hη : SmoothLocalTest Ω η)
    (α G U V B : ℝ) (hα : 0<α) (hα₁ : α≤1)
    (hG : 0≤G) (hU : 0≤U) (hV : 0≤V) (hB : 0≤B)
    (gH : ActualGraphLocalScalarHolderBound Ω α G g)
    (uH : ActualGraphLocalScalarHolderBound Ω α U u)
    (vH : ∀ j,ActualGraphLocalScalarHolderBound Ω α V (v j))
    (AH : ∀ i j,ActualGraphLocalScalarHolderBound Ω α B (fun x=>A x i j)) :
    ∃ C≥0,actualNewtonScalarHolderBound α C (actualGraphCutSchauderH η u g v A) := by
  obtain ⟨⟨Ce,Cen,Ceh⟩,D,DD⟩ :=
    actualGraph_same_cutoff_three_differential_prices η hη.1 hη.2.1 α hα hα₁
  have off (p : SpaceModel→ℝ) (hp : SmoothLocalTest Ω p) :
      ∀ x∉Ω,p x=0 := fun x h=>image_eq_zero_of_notMem_tsupport (fun z=>h (hp.2.2 z))
  obtain ⟨C0,C0n,C0h⟩ := actualGraph_cut_local_scalarHolder_exists_price Ω α Ce G Cen hG
    η g (off η hη) Ceh gH
  let P := fun (i j : Ix3) x=>graphDir (endUnitAxis i) η x*(A x i j*v j x)
  let Q := fun (i j : Ix3) x=>graphCoreHessian η x i j*(A x i j*u x)
  have pH (i j : Ix3) : ∃ C≥0, actualNewtonScalarHolderBound α C (P i j) := by
    obtain ⟨K,hK,T⟩ := D i
    exact actualGraph_cut_local_scalarHolder_exists_price Ω α K (2*B*V) hK (by positivity)
      _ _ (off _ (hη.directional (endUnitAxis i))) T
      (actualGraph_local_scalar_Holder_product Ω α B V hB hV _ _ (AH i j) (vH j))
  have qH (i j : Ix3) : ∃ C≥0, actualNewtonScalarHolderBound α C (Q i j) := by
    obtain ⟨K,hK,T⟩ := DD i j
    exact actualGraph_cut_local_scalarHolder_exists_price Ω α K (2*B*U) hK (by positivity)
      _ _ (off _ ((hη.directional (endUnitAxis j)).directional (endUnitAxis i))) T
      (actualGraph_local_scalar_Holder_product Ω α B U hB hU _ _ (AH i j) uH)
  choose cp cp₀ cp₁ using pH
  choose cq cq₀ cq₁ using qH
  have S (i : Ix3) := actualGraph_global_scalar_Holder_finite_sum (Finset.univ : Finset Ix3) α
    (P i) (cp i) (fun j _=>cp₁ i j)
  have T (i : Ix3) := actualGraph_global_scalar_Holder_finite_sum (Finset.univ : Finset Ix3) α
    (Q i) (cq i) (fun j _=>cq₁ i j)
  have Sp := actualGraph_global_scalar_Holder_finite_sum (Finset.univ : Finset Ix3) α
    (fun i x=>∑ j : Ix3,P i j x) (fun i=>∑ j : Ix3,cp i j) (fun i _=>S i)
  have Tp := actualGraph_global_scalar_Holder_finite_sum (Finset.univ : Finset Ix3) α
    (fun i x=>∑ j : Ix3,Q i j x) (fun i=>∑ j : Ix3,cq i j) (fun i _=>T i)
  have M := actualGraph_global_scalar_Holder_scale α _ 2 _ Sp
  have E := actualNewton_scalar_Holder_add (fun x=>η x*g x) _ α C0 _ C0h M
  have J := actualNewton_scalar_Holder_add _ _ α _ _ E Tp
  have e : (fun x=>((η x*g x)+2*(∑ i : Ix3,∑ j : Ix3,P i j x))+
      (∑ i : Ix3,∑ j : Ix3,Q i j x))=actualGraphCutSchauderH η u g v A := by
    funext x
    unfold P Q actualGraphCutSchauderH graphCoreHessian graphDir chartDirectional
    simp_rw [Finset.mul_sum]
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
  refine ⟨C0+|2| * (∑ i : Ix3,∑ j : Ix3,cp i j)+(∑ i : Ix3,∑ j : Ix3,cq i j),?_,?_⟩
  · have b : 0≤∑ i : Ix3,∑ j : Ix3,cp i j := Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>cp₀ i j))
    have c : 0≤∑ i : Ix3,∑ j : Ix3,cq i j := Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>cq₀ i j))
    positivity
  · rw [←e]
    exact J

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_fixed_cutoff_support_of_true_lower_source
#print axioms EMClassification.Tod4.actualGraph_actual_cutoff_produces_Holder_lower_source
