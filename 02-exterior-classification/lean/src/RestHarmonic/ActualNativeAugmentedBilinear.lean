import integration_tod3.RestActualNativeAugmentation

/-! Exact quadratic coefficient construction for the augmented
system: the mixed derivative term is a linear first-slot
functional paired with a linear second-slot functional. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

abbrev RestNativeJetValues (I : Type*) := RestNativeJet I→ℝ
abbrev RestNativeJetLinear (I : Type*) := RestNativeJetValues I→ₗ[ℝ]ℝ
abbrev RestNativeJetBilinear (I : Type*) := RestNativeJetValues I→ₗ[ℝ]RestNativeJetLinear I

def restNativeJetEvaluation {I : Type*} (i : RestNativeJet I) : RestNativeJetLinear I where
  toFun P := P i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restNativeDerivativeRead {I : Type*} (d : Ix3) :
    RestNativeJetValues (RestNativeAugmented I)→ₗ[ℝ](I→ℝ) where
  toFun P i := P (d,Sum.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restNativeProductOfFirstSlots {I : Type*}
    (a b : RestNativeJetLinear I) : RestNativeJetBilinear I where
  toFun p := a p • b
  map_add' p q := by simp only [map_add,add_smul]
  map_smul' r p := by simp only [map_smul,RingHom.id_apply,smul_eq_mul,mul_smul]

theorem rest_native_first_product_reads
    {I : Type*} (a b : RestNativeJetLinear I) (p q : RestNativeJetValues I) :
    restNativeProductOfFirstSlots a b p q=a p*b q := rfl

def restNativeAugmentedBilinear {I : Type*} [Fintype I]
    (A : (I→ℝ)→Matrix Ix3 Ix3 ℝ) (C : (I→ℝ)→I→RestNativeJet I→RestNativeJet I→ℝ)
    (Z : RestNativeAugmented I→ℝ) (k : RestNativeAugmented I) :
    RestNativeJetBilinear (RestNativeAugmented I) :=
  let U := restNativeAugmentReadOld Z
  let o := fun p=>restNativeJetEvaluation (restNativeLiftOldJet p)
  Sum.elim
    (fun i=>∑ p,∑ q,C U i p q • restNativeProductOfFirstSlots (o p) (o q))
    (fun di=>
      let d := di.1
      let i := di.2
      let n := fun p=>restNativeJetEvaluation (restNativeLiftNextJet d p)
      let dU := restNativeAugmentReadDerivative Z d
      (∑ p,∑ q,fderiv ℝ (fun V=>C V i p q) U dU • restNativeProductOfFirstSlots (o p) (o q))+
      (∑ p,∑ q,C U i p q • restNativeProductOfFirstSlots (n p) (o q))+
      (∑ p,∑ q,C U i p q • restNativeProductOfFirstSlots (o p) (n q))-
      ∑ a : Ix3,∑ b : Ix3,restNativeProductOfFirstSlots
        (((fderiv ℝ (fun V=>A V a b) U).toLinearMap).comp (restNativeDerivativeRead d))
        (restNativeJetEvaluation (a,Sum.inr (b,i))))
    k

theorem rest_actual_augmented_source_is_bilinear_in_new_first_jet
    {I : Type*} [Fintype I]
    (A : (I→ℝ)→Matrix Ix3 Ix3 ℝ) (C : (I→ℝ)→I→RestNativeJet I→RestNativeJet I→ℝ)
    (Z : RestNativeAugmented I→ℝ) (P : RestNativeJetValues (RestNativeAugmented I))
    (k : RestNativeAugmented I) :
    restNativeAugmentedBilinear A C Z k P P=restNativeAugmentedQuadratic A C Z P k := by
  unfold restNativeAugmentedBilinear restNativeAugmentedQuadratic
  cases k with
  | inl i =>
    simp only [Sum.elim_inl,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,rest_native_first_product_reads]
    exact Finset.sum_congr rfl (fun p _=>Finset.sum_congr rfl (fun q _=>by
      change C (restNativeAugmentReadOld Z) i p q*(P (restNativeLiftOldJet p)*P (restNativeLiftOldJet q))=_
      ring))
  | inr di =>
    simp only [Sum.elim_inr,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul,rest_native_first_product_reads]
    change (∑ p,∑ q,_*(P (restNativeLiftOldJet p)*P (restNativeLiftOldJet q)))+
      (∑ p,∑ q,_*(P (restNativeLiftNextJet di.1 p)*P (restNativeLiftOldJet q)))+
      (∑ p,∑ q,_*(P (restNativeLiftOldJet p)*P (restNativeLiftNextJet di.1 q)))-
      (∑ a : Ix3,∑ b : Ix3,_*P (a,.inr (b,di.2)))=_
    simp only [mul_assoc,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,restNativeDerivativeRead]
    rfl

def restNativeSingle {I : Type*} (i : RestNativeJet I) : RestNativeJetValues I := by
  classical
  exact Pi.single i 1

theorem rest_actual_bilinear_finite_coordinate_read
    {I : Type*} [Fintype I] (B : RestNativeJetBilinear I) (P Q : RestNativeJetValues I) :
    B P Q=∑ i,∑ j,B (restNativeSingle i) (restNativeSingle j)*P i*Q j := by
  classical
  have E (p : RestNativeJetValues I) : (∑ i,p i • restNativeSingle i)=p := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,restNativeSingle,Pi.single_apply]
    simp [mul_ite]
  calc
    _=B (∑ i,P i • restNativeSingle i) (∑ j,Q j • restNativeSingle j) := by rw [E,E]
    _=_ := by
      rw [map_sum B]
      simp only [LinearMap.sum_apply,LinearMap.map_smul,LinearMap.smul_apply,smul_eq_mul]
      refine Finset.sum_congr rfl (fun i _=>?_ )
      rw [map_sum (B (restNativeSingle i)),Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _=>?_ )
      rw [map_smul,smul_eq_mul]
      ring

#print axioms rest_actual_augmented_source_is_bilinear_in_new_first_jet
#print axioms rest_actual_bilinear_finite_coordinate_read
end
end EMClassification.Tod3.RestHarmonic