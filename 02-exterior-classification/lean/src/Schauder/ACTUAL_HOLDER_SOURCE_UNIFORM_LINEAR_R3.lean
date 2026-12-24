import TOD4_SCHAUDER_ACTUAL_TRUE_HOLDER_LOWER_SOURCE_R2

/-! A uniform lower-source price with the same cutoff fixed
before the data. In particular the dependence on the lower
u and Du norms is linear, as required for absorption. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_cut_local_scalarHolder_explicit_price
    (U : Set SpaceModel) (α B M : ℝ) (hB : 0≤B) (hM : 0≤M)
    (χ f : SpaceModel→ℝ) (s : ∀ x∉U,χ x=0)
    (b : actualNewtonScalarHolderBound α B χ) (h : ActualGraphLocalScalarHolderBound U α M f) :
    actualNewtonScalarHolderBound α (3*B*M) (fun x=>χ x*f x) := by
  have T := actualGraph_cutoff_Holder_local_to_global U χ f α B B M M
    hB hB hM hM s b.1 b.2 h.1 h.2
  (convert T using 1; ring)

set_option maxHeartbeats 950000 in
theorem actualGraph_cutoff_Holder_lower_source_uniform_linear
    (Ω : Opens SpaceModel) (η : SpaceModel→ℝ) (hη : SmoothLocalTest Ω η)
    (α : ℝ) (hα : 0<α) (hα₁ : α≤1) :
    ∃ K≥0,∀ (u g : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ) (A : SpaceModel→Matrix Ix3 Ix3 ℝ)
      (G U V B : ℝ),0≤G→0≤U→0≤V→0≤B→
      ActualGraphLocalScalarHolderBound Ω α G g→
      ActualGraphLocalScalarHolderBound Ω α U u→
      (∀ j,ActualGraphLocalScalarHolderBound Ω α V (v j))→
      (∀ i j,ActualGraphLocalScalarHolderBound Ω α B (fun x=>A x i j))→
      actualNewtonScalarHolderBound α (K*(G+B*(U+V))) (actualGraphCutSchauderH η u g v A) := by
  obtain ⟨⟨Ce,Ce₀,CeH⟩,D,DD⟩ :=
    actualGraph_same_cutoff_three_differential_prices η hη.1 hη.2.1 α hα hα₁
  choose Cp Cp₀ CpH using D
  choose Cq Cq₀ CqH using DD
  let Psum := ∑ i : Ix3,∑ j : Ix3,Cp i
  let Qsum := ∑ i : Ix3,∑ j : Ix3,Cq i j
  have PP : 0≤Psum := Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun _ _=>Cp₀ i))
  have QQ : 0≤Qsum := Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>Cq₀ i j))
  let K := 3*Ce+12*Psum+6*Qsum
  have K₀ : 0≤K := by dsimp only [K]; linarith only [Ce₀,PP,QQ]
  refine ⟨K,K₀,?_⟩
  intro u g v A G U V B hG hU hV hB gH uH vH AH
  have off (p : SpaceModel→ℝ) (hp : SmoothLocalTest Ω p) :
      ∀ x∉Ω,p x=0 := fun x h=>image_eq_zero_of_notMem_tsupport (fun z=>h (hp.2.2 z))
  have H0 := actualGraph_cut_local_scalarHolder_explicit_price Ω α Ce G Ce₀ hG
    η g (off η hη) CeH gH
  let P := fun (i j : Ix3) x=>graphDir (endUnitAxis i) η x*(A x i j*v j x)
  let Q := fun (i j : Ix3) x=>graphCoreHessian η x i j*(A x i j*u x)
  have pH (i j : Ix3) : actualNewtonScalarHolderBound α (3*Cp i*(2*B*V)) (P i j) :=
    actualGraph_cut_local_scalarHolder_explicit_price Ω α (Cp i) (2*B*V) (Cp₀ i) (by positivity)
      _ _ (off _ (hη.directional (endUnitAxis i))) (CpH i)
      (actualGraph_local_scalar_Holder_product Ω α B V hB hV _ _ (AH i j) (vH j))
  have qH (i j : Ix3) : actualNewtonScalarHolderBound α (3*Cq i j*(2*B*U)) (Q i j) :=
    actualGraph_cut_local_scalarHolder_explicit_price Ω α (Cq i j) (2*B*U) (Cq₀ i j) (by positivity)
      _ _ (off _ ((hη.directional (endUnitAxis j)).directional (endUnitAxis i))) (CqH i j)
      (actualGraph_local_scalar_Holder_product Ω α B U hB hU _ _ (AH i j) uH)
  let cp := fun i (_ : Ix3)=>3*Cp i*(2*B*V)
  let cq := fun i j=>3*Cq i j*(2*B*U)
  have S (i : Ix3) := actualGraph_global_scalar_Holder_finite_sum (Finset.univ : Finset Ix3) α
    (P i) (cp i) (fun j _=>pH i j)
  have T (i : Ix3) := actualGraph_global_scalar_Holder_finite_sum (Finset.univ : Finset Ix3) α
    (Q i) (cq i) (fun j _=>qH i j)
  have Sp := actualGraph_global_scalar_Holder_finite_sum (Finset.univ : Finset Ix3) α
    (fun i x=>∑ j : Ix3,P i j x) (fun i=>∑ j : Ix3,cp i j) (fun i _=>S i)
  have Tp := actualGraph_global_scalar_Holder_finite_sum (Finset.univ : Finset Ix3) α
    (fun i x=>∑ j : Ix3,Q i j x) (fun i=>∑ j : Ix3,cq i j) (fun i _=>T i)
  have M := actualGraph_global_scalar_Holder_scale α _ 2 _ Sp
  have E := actualNewton_scalar_Holder_add (fun x=>η x*g x) _ α _ _ H0 M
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
  change actualNewtonScalarHolderBound α _
    (fun x=>((η x*g x)+2*(∑ i : Ix3,∑ j : Ix3,P i j x))+(∑ i : Ix3,∑ j : Ix3,Q i j x)) at J
  rw [e] at J
  have pcalc : (∑ i : Ix3,∑ j : Ix3,cp i j)=6*B*V*Psum := by
    unfold Psum
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold cp
    ring
  have qcalc : (∑ i : Ix3,∑ j : Ix3,cq i j)=6*B*U*Qsum := by
    unfold Qsum
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold cq
    ring
  simp only [abs_of_nonneg (by norm_num : (0:ℝ)≤2),pcalc,qcalc] at J
  have bm : 0≤B*(U+V) := mul_nonneg hB (add_nonneg hU hV)
  have pl : 6*B*V*Psum≤6*Psum*(B*(U+V)) := by
    have h : V≤U+V := le_add_of_nonneg_left hU
    have D := mul_le_mul_of_nonneg_left h (mul_nonneg hB PP)
    linarith only [D]
  have ql : 6*B*U*Qsum≤6*Qsum*(B*(U+V)) := by
    have h : U≤U+V := le_add_of_nonneg_right hV
    have D := mul_le_mul_of_nonneg_left h (mul_nonneg hB QQ)
    linarith only [D]
  have price : 3*Ce*G+2*(6*B*V*Psum)+(6*B*U*Qsum)≤K*(G+B*(U+V)) := by
    dsimp only [K]
    nlinarith only [pl,ql,mul_nonneg Ce₀ bm,mul_nonneg PP hG,mul_nonneg QQ hG]
  exact ⟨fun x=>(J.1 x).trans price,fun x y=>(J.2 x y).trans
    (mul_le_mul_of_nonneg_right price (Real.rpow_nonneg (norm_nonneg (x-y)) _))⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_cut_local_scalarHolder_explicit_price
#print axioms EMClassification.Tod4.actualGraph_cutoff_Holder_lower_source_uniform_linear
