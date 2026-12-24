import TOD4_SCHAUDER_ACTUAL_NORMALIZED_FIXED_QUANTITATIVE_R4
import TOD4_SCHAUDER_ACTUAL_HOLDER_RETURN_FROM_FIXED_PLATEAU_R2
import TOD4_SCHAUDER_ACTUAL_SCALED_PHYSICAL_PREPARE_R5
import TOD4_SCHAUDER_ACTUAL_SAME_LOCAL_SMALLNESS_R2
import TOD4_SCHAUDER_ACTUAL_LOCAL_DATA_TRANSPORT
import TOD4_SCHAUDER_ACTUAL_ORIGINAL_GERM_RETURN

/-! Local Schauder regularity on the original scalar graph:
a symmetric positive original principal matrix, actual
Cα coefficient/source and original Cα slopes with H² weak
jets suffice. The output concerns the original function u. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

set_option maxHeartbeats 1750000 in
theorem actualGraph_original_weak_solution_has_Holder_Hessian
    (z : SpaceModel) (R α c : ℝ) (hR : 0<R) (hα : 0<α) (hα₁ : α<1) (hc : 0≤c)
    (u src : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ) (w : Ix3→Ix3→SpaceModel→ℝ)
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ)
    (sym : ∀ x∈ball z R,∀ i j,A x i j=A x j i)
    (pos : ∀ q : Tangent,q≠0→0<spinPhysicalQuadratic (A z) q)
    (uH : ActualGraphLocalScalarHolderBound (closedBall z R) α c u)
    (gH : ActualGraphLocalScalarHolderBound (closedBall z R) α c src)
    (vH : ∀ j,ActualGraphLocalScalarHolderBound (closedBall z R) α c (v j))
    (AH : ∀ i j,ActualGraphLocalScalarHolderBound (closedBall z R) α c (fun x=>A x i j))
    (iu : MemLp u 2 ((volume : Measure SpaceModel).restrict (ball z R)))
    (iv : ∀ j,MemLp (v j) 2 ((volume : Measure SpaceModel).restrict (ball z R)))
    (iw : ∀ i j,MemLp (w i j) 2 ((volume : Measure SpaceModel).restrict (ball z R)))
    (du : ∀ j,TestedWeakDerivative volume (actualGraphAffineBall z R) (endUnitAxis j) u (v j))
    (dv : ∀ i j,TestedWeakDerivative volume (actualGraphAffineBall z R) (endUnitAxis i) (v j) (w i j))
    (eq : ∀ᵐ x ∂(volume : Measure SpaceModel).restrict (ball z R),
      actualNewtonMatrixContraction A (fun x i j=>w i j x) x=src x) :
    ∃ ρ>0,∃ C≥0,ContDiffOn ℝ 2 u (ball z ρ) ∧
      ∀ i j,ActualGraphLocalScalarHolderBound (ball z ρ) α C (fun x=>graphCoreHessian u x i j) := by
  obtain ⟨D,S,hD,hS,η,χ,ηg,χs,⟨K,hK,χH⟩,solve⟩ := actualGraph_normalized_fixed_cutoffs_quantitative α hα hα₁
  let L := (actualSpinCoframe (A z)).transpose
  let P := (actualSpinCoframe (A z))⁻¹
  obtain ⟨lk,kl,unit⟩ := actualGraph_positive_cholesky_normalized_frame (A z)
    (sym z (mem_ball_self hR)) pos
  let E₀ := actualGraphMatrixCoordinateEquiv L P.transpose lk kl
  let M := ∑ i : Ix3,∑ j : Ix3,|P i j|
  have hM : 0≤M := Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>abs_nonneg (P i j)))
  have pM (i j : Ix3) : |P i j|≤M :=
    (Finset.single_le_sum (fun k _=>abs_nonneg (P i k)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun l _=>abs_nonneg (P k l))) (Finset.mem_univ i))
  obtain ⟨r,e,hr,he,size,one,two,B⟩ := actualGraph_same_local_coefficient_radius_and_contractions
    A P E₀.toContinuousLinearMap z χ α R M c K K (2*D) hα hR hM hc hK hK (by positivity) pM unit
    (fun x hx y hy i j=>(AH i j).2 x hx y hy) χs χH.1 χH.2
  let q := actualGraph_scaled_inverse_pair L P.transpose lk kl r hr.ne'
  let E := actualGraphMatrixCoordinateEquiv (r • L) (r⁻¹ • P.transpose) q.1 q.2
  let a := actualGraphSchauderAffine z E
  let O := actualGraphAffineBall (0:SpaceModel) 2
  let U := u∘a
  let V := fun j x=>∑ k : Ix3,r*L k j*v k (a x)
  let W := fun i j x=>∑ k : Ix3,r*L k j*(∑ l : Ix3,r*L l i*w l k (a x))
  let Q := actualGraphNormalizedCoefficient A P E₀.toContinuousLinearMap z r
  let g := fun x=>r^2*src (a x)
  obtain ⟨aInside,mU,mV,mW,dU,dV,eqQ⟩ :=
    actualGraph_scaled_affine_ball_weak_equation z R r hr L P.transpose lk kl u src v w A
      iu iv iw du dv eq size
  obtain ⟨aScale,_⟩ := actualGraph_scaled_real_affine_is_same_map L P.transpose lk kl r hr.ne'
  have ident (x : SpaceModel) : a x=z+r • E₀ x := by
    change z+E x=z+r • E₀ x
    rw [aScale x]
  let d := r*‖E₀.toContinuousLinearMap‖
  have d₀ : 0≤d := mul_nonneg hr.le (norm_nonneg _)
  have aL (x y : SpaceModel) : ‖a x-a y‖≤d*‖x-y‖ := by
    rw [ident,ident,add_sub_add_left_eq_sub,←smul_sub,←map_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    rw [show d*‖x-y‖=r*(‖E₀.toContinuousLinearMap‖*‖x-y‖) from mul_assoc _ _ _]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm E₀.toContinuousLinearMap (x-y)) hr.le
  have aO : MapsTo a O (closedBall z R) :=
    fun _ hx=>ball_subset_closedBall (aInside _ (ball_subset_closedBall hx))
  let c₁ := c*(1+d^α)
  have h₁ : 0≤c₁ := mul_nonneg hc (add_nonneg zero_le_one (Real.rpow_nonneg d₀ _))
  have funH (f : SpaceModel→ℝ) (F : ActualGraphLocalScalarHolderBound (closedBall z R) α c f) :
      ActualGraphLocalScalarHolderBound O α c₁ (f∘a) :=
    actualGraph_Holder_local_scalar_along_affine _ O a f c d α hc d₀ hα.le aO aL F
  have H : ActualGraphLocalScalarHolderBound O α c₁ U := funH u uH
  have Hg : ActualGraphLocalScalarHolderBound O α (|r^2| * c₁) g :=
    actualGraph_Holder_local_scalar_scaled O α c₁ (r^2) (src∘a) (funH src gH)
  let kV := fun j : Ix3=>∑ k : Ix3,|r*L k j| * c₁
  have kV₀ (j : Ix3) : 0≤kV j :=
    Finset.sum_nonneg (fun k _=>mul_nonneg (abs_nonneg (r*L k j)) h₁)
  have HV (j : Ix3) : ActualGraphLocalScalarHolderBound O α (kV j) (V j) :=
    actualGraph_Holder_local_scalar_sum O α Finset.univ (fun k : Ix3=>|r*L k j| * c₁)
      (fun k x=>r*L k j*v k (a x))
      (fun k _=>actualGraph_Holder_local_scalar_scaled O α c₁ (r*L k j) (v k∘a) (funH (v k) (vH k)))
  have eQ (x : SpaceModel) : Q x=P.transpose*A (a x)*P := by
    unfold Q actualGraphNormalizedCoefficient
    rw [ident]
    rfl
  have HQ (i j : Ix3) : ActualGraphLocalScalarHolderBound O α (9*M^2*c₁) (fun x=>Q x i j) := by
    simp only [eQ]
    exact actualGraph_Holder_local_congruence O α c₁ M h₁ hM P pM (A∘a)
      (fun k l=>funH (fun x=>A x k l) (AH k l)) i j
  have QS (x : SpaceModel) (hx : x∈O) (i j : Ix3) : Q x i j=Q x j i := by
    have s : (A (a x)).transpose=A (a x) :=
      Matrix.ext (fun k l=>sym _ (aInside _ (ball_subset_closedBall hx)) l k)
    have t : (Q x).transpose=Q x := by
      rw [eQ,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,s,Matrix.mul_assoc]
    exact congrArg (fun F : Matrix Ix3 Ix3 ℝ=>F j i) t
  let S₁ := ∑ j : Ix3,kV j
  have s₀ : 0≤S₁ := Finset.sum_nonneg (fun j _=>kV₀ j)
  let c' := c₁+|r^2| * c₁+S₁+9*M^2*c₁
  have g₀ : 0≤|r^2| * c₁ := mul_nonneg (abs_nonneg _) h₁
  have q₀ : 0≤9*M^2*c₁ := by positivity
  have c'₀ : 0≤c' := by dsimp only [c']; linarith only [h₁,g₀,s₀,q₀]
  have push (f : SpaceModel→ℝ) (R₀ : ℝ) (t : R₀≤c') (F : ActualGraphLocalScalarHolderBound O α R₀ f) :=
    actualGraph_Holder_local_mono_constant O α R₀ c' t f F
  have hQ : 18*D*e≤1/2 := by
    have w : 2*(18*D*e)<1 := by convert one using 1; ring
    linarith only [w]
  obtain ⟨cw,hW⟩ := solve U g V W Q c' c' c' c' e c'₀ c'₀ c'₀ c'₀ he hQ two QS
      (push U c₁ (by dsimp only [c']; linarith only [g₀,s₀,q₀]) H)
      (push g _ (by dsimp only [c']; linarith only [h₁,s₀,q₀]) Hg)
      (fun j=>push (V j) _ (by
        have b : kV j≤S₁ := Finset.single_le_sum (fun k _=>kV₀ k) (Finset.mem_univ j)
        dsimp only [c']
        linarith only [b,h₁,g₀,q₀]) (HV j))
      (fun i j=>push _ _ (by dsimp only [c']; linarith only [h₁,g₀,s₀]) (HQ i j))
      mU mV mW dU dV eqQ B
  let H₀ := 2*D*S*(c'+c'*(c'+c'))
  have H₀p : 0≤H₀ := by dsimp [H₀]; positivity
  exact actualGraph_Holder_original_cutoff_plateau_small_ball z E u η α H₀ hα.le H₀p ηg cw hW

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_original_weak_solution_has_Holder_Hessian
