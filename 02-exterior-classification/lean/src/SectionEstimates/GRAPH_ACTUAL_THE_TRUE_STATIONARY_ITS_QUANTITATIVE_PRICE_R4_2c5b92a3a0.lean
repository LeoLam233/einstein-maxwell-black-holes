import TOD4_GRAPH_ACTUAL_TILTED_MOVING_INVERSE_FIRST_JET_R2
import TOD4_GRAPH_ACTUAL_OBSERVER_COVARIANT_SECOND_R2
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

set_option maxHeartbeats 4500000 in
/-- The second derivative of the composed genuine chart maps,
with no assumption that the change of coordinates is linear. -/
theorem actualGraph_true_second_differential_of_a_native_composition_keeps_both_actual_terms
    (j : E→F) (v : F→G) (x a b : E)
    (hj : ContDiffAt ℝ (1+1) j x) (hv : ContDiffAt ℝ (1+1) v (j x))
    (near : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ j y ∧ DifferentiableAt ℝ v (j y)) :
    fderiv ℝ (fderiv ℝ (v∘j)) x a b =
      fderiv ℝ (fderiv ℝ v) (j x) (fderiv ℝ j x a) (fderiv ℝ j x b)+
      fderiv ℝ v (j x) (fderiv ℝ (fderiv ℝ j) x a b) := by
  let J := fderiv ℝ j
  let L := fderiv ℝ v
  have hdJ : DifferentiableAt ℝ J x := ((hj.fderiv_right (m:=1) (by simp)).differentiableAt (by decide))
  have hdL : DifferentiableAt ℝ L (j x) := ((hv.fderiv_right (m:=1) (by simp)).differentiableAt (by decide))
  have hdV : DifferentiableAt ℝ (L∘j) x := hdL.comp x (hj.differentiableAt (by decide))
  have hBare := (hdV.hasFDerivAt.clm_apply
    (hdJ.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜:=ℝ) b x))).fderiv
  have h := congrArg (fun Q : E→L[ℝ]G=>Q a) hBare
  simp only [add_apply,ContinuousLinearMap.comp_apply,zero_apply,map_zero,zero_add] at h
  have dComp : fderiv ℝ (L∘j) x=(fderiv ℝ L (j x)).comp (J x) :=
    (hdL.hasFDerivAt.comp x (hj.differentiableAt (by decide)).hasFDerivAt).fderiv
  have P : (fun y=>fderiv ℝ (v∘j) y b)=ᶠ[𝓝 x] fun y=>L (j y) (J y b) := by
    filter_upwards [near] with y hy
    have z := (hy.2.hasFDerivAt.comp y hy.1.hasFDerivAt).fderiv
    exact congrArg (fun Q : E→L[ℝ]G=>Q b) z
  have hQ := (((hv.comp x hj).fderiv_right (m:=1) (by simp)).differentiableAt (by decide)).hasFDerivAt
  have fRead : fderiv ℝ (fun y=>fderiv ℝ (v∘j) y b) x a=fderiv ℝ (fderiv ℝ (v∘j)) x a b := by
    have z := (hQ.clm_apply (hasFDerivAt_const (𝕜:=ℝ) b x)).fderiv
    rw [z]
    simp only [add_apply,ContinuousLinearMap.comp_apply,zero_apply,map_zero,zero_add]
    rfl
  rw [←fRead,P.fderiv_eq]
  change fderiv ℝ (fun y=>(L∘j) y (J y b)) x a=_
  rw [h]
  change L (j x) (fderiv ℝ J x a b)+fderiv ℝ (L∘j) x a (J x b)=_
  rw [dComp,ContinuousLinearMap.comp_apply,add_comm]

set_option maxHeartbeats 7000000 in
/-- Exact two-jet of the same actual inverse from the common
stationary projection window. Its second-order price is cubic
in the inverse first differential, with a single true tilted
second derivative of the spatial projection. -/
theorem actualGraph_true_stationary_inverse_reads_its_actual_second_derivative_with_the_cubic_price
    (I : OpenPartialHomeomorph SpaceModel SpaceModel) (f : SpaceModel→SpaceModel)
    (y : SpaceModel) (Y : y∈I.target) (eq : ∀ x∈I.source,I x=f x)
    (J : SpaceModel≃L[ℝ]SpaceModel)
    (D : HasFDerivAt f J.toContinuousLinearMap (I.symm y))
    (C : ∀ x∈I.source,ContDiffAt ℝ ∞ f x)
    (B : ∀ z∈I.target,ContDiffAt ℝ ∞ I.symm z) (a b : SpaceModel) :
    let x := I.symm y
    let A := J.symm.toContinuousLinearMap
    let d := fderiv ℝ (fderiv ℝ I.symm) y a b
    d= -A (fderiv ℝ (fderiv ℝ f) x (A a) (A b)) ∧
      ‖d‖≤‖A‖^3*‖fderiv ℝ (fderiv ℝ f) x‖*‖a‖*‖b‖ := by
  intro x A d
  have X : x∈I.source := I.map_target Y
  have CI : ContDiffAt ℝ ∞ I.symm y := B y Y
  have CF : ContDiffAt ℝ ∞ f x := C x X
  have F' := actualGraph_same_chosen_stationary_inverse_reads_true_derivative I f y Y eq J D CF
  have root : (fun z=>fderiv ℝ (f∘I.symm) z) =ᶠ[𝓝 y]
      (fun _=>ContinuousLinearMap.id ℝ SpaceModel) := by
    filter_upwards [I.open_target.eventually_mem Y] with z Z
    have Q : f∘I.symm=ᶠ[𝓝 z] (id : SpaceModel→SpaceModel) := by
      filter_upwards [I.open_target.eventually_mem Z] with w W
      exact (eq _ (I.map_target W)).symm.trans (I.right_inv W)
    rw [Q.fderiv_eq,(hasFDerivAt_id z).fderiv]
  have H := actualGraph_true_second_differential_of_a_native_composition_keeps_both_actual_terms
    I.symm f y a b (CI.of_le (by simp)) (CF.of_le (by simp))
    ((I.open_target.eventually_mem Y).mono (fun z Z=>
      ⟨(B z Z).differentiableAt (by simp),(C _ (I.map_target Z)).differentiableAt (by simp)⟩))
  have constD : fderiv ℝ (fun _ : SpaceModel=>ContinuousLinearMap.id ℝ SpaceModel) y=0 :=
    (hasFDerivAt_const (c:=ContinuousLinearMap.id ℝ SpaceModel) y).fderiv
  rw [root.fderiv_eq,constD,F'.fderiv,D.fderiv] at H
  simp only [zero_apply] at H
  change 0=fderiv ℝ (fderiv ℝ f) x (A a) (A b)+J d at H
  have main : d= -A (fderiv ℝ (fderiv ℝ f) x (A a) (A b)) := by
    have M : J d= -(fderiv ℝ (fderiv ℝ f) x (A a) (A b)) := by
      calc
        J d=(fderiv ℝ (fderiv ℝ f) x (A a) (A b)+J d)-fderiv ℝ (fderiv ℝ f) x (A a) (A b) := by abel
        _= -(fderiv ℝ (fderiv ℝ f) x (A a) (A b)) := by rw [←H,zero_sub]
    have N := congrArg (fun z=>J.symm z) M
    rw [J.symm_apply_apply,map_neg] at N
    exact N
  refine ⟨main,?_⟩
  rw [main,norm_neg]
  let Q := fderiv ℝ (fderiv ℝ f) x
  have bb : ‖Q (A a) (A b)‖≤(‖Q‖*(‖A‖*‖a‖))*(‖A‖*‖b‖) := by
    calc
      _≤‖Q (A a)‖*‖A b‖ := (Q (A a)).le_opNorm (A b)
      _≤(‖Q‖*‖A a‖)*‖A b‖ := mul_le_mul_of_nonneg_right (Q.le_opNorm (A a)) (norm_nonneg _)
      _≤_ := mul_le_mul (mul_le_mul_of_nonneg_left (A.le_opNorm a) (norm_nonneg Q)) (A.le_opNorm b)
        (norm_nonneg _) (by positivity)
  calc
    ‖A (Q (A a) (A b))‖≤‖A‖*‖Q (A a) (A b)‖ := A.le_opNorm _
    _≤‖A‖*((‖Q‖*(‖A‖*‖a‖))*(‖A‖*‖b‖)) := mul_le_mul_of_nonneg_left bb (norm_nonneg _)
    _=‖A‖^3*‖Q‖*‖a‖*‖b‖ := by ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_true_second_differential_of_a_native_composition_keeps_both_actual_terms
#print axioms EMClassification.Tod4.actualGraph_true_stationary_inverse_reads_its_actual_second_derivative_with_the_cubic_price
