import TOD4_SCHAUDER_ACTUAL_NORMALIZED_FIXED_QUANTITATIVE_R4
import TOD4_SCHAUDER_ACTUAL_HOLDER_RETURN_FROM_FIXED_PLATEAU_R2
import TOD4_SCHAUDER_ACTUAL_SCALED_PHYSICAL_PREPARE_R5
import TOD4_SCHAUDER_ACTUAL_COMMON_RADIUS_CENTER_ERROR_R2
import TOD4_SCHAUDER_ACTUAL_LOCAL_DATA_TRANSPORT
import TOD4_SCHAUDER_ACTUAL_ORIGINAL_GERM_RETURN

/-! Uniform local Schauder regularity on the original scalar graph:
a symmetric positive original principal matrix, actual
Cα coefficient/source and original Cα slopes with H² weak
jets suffice. The output concerns the original function u. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

set_option maxHeartbeats 3100000 in
theorem actualGraph_original_convergent_coefficients_share_one_Holder_Hessian_price
    (z : SpaceModel) (R α c : ℝ) (hR : 0<R) (hα : 0<α) (hα₁ : α<1) (hc : 0≤c)
    (As : ℕ→SpaceModel→Matrix Ix3 Ix3 ℝ) (A₀ : Matrix Ix3 Ix3 ℝ)
    (sym₀ : ∀ i j,A₀ i j=A₀ j i)
    (pos : ∀ q : Tangent,q≠0→0<spinPhysicalQuadratic A₀ q)
    (sym : ∀ n x,x∈ball z R→∀ i j,As n x i j=As n x j i)
    (AH : ∀ n i j,ActualGraphLocalScalarHolderBound (closedBall z R) α c (fun x=>As n x i j))
    (AL : ∀ i j,Tendsto (fun n=>As n z i j) atTop (𝓝 (A₀ i j))) :
    ∃ ρ>0,∃ C≥0,∀ᶠ n in atTop,
      ∀ (u src : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ) (w : Ix3→Ix3→SpaceModel→ℝ),
      ActualGraphLocalScalarHolderBound (closedBall z R) α c u →
      ActualGraphLocalScalarHolderBound (closedBall z R) α c src →
      (∀ j,ActualGraphLocalScalarHolderBound (closedBall z R) α c (v j)) →
      MemLp u 2 ((volume : Measure SpaceModel).restrict (ball z R)) →
      (∀ j,MemLp (v j) 2 ((volume : Measure SpaceModel).restrict (ball z R))) →
      (∀ i j,MemLp (w i j) 2 ((volume : Measure SpaceModel).restrict (ball z R))) →
      (∀ j,TestedWeakDerivative volume (actualGraphAffineBall z R) (endUnitAxis j) u (v j)) →
      (∀ i j,TestedWeakDerivative volume (actualGraphAffineBall z R) (endUnitAxis i) (v j) (w i j)) →
      (∀ᵐ x ∂(volume : Measure SpaceModel).restrict (ball z R),
        actualNewtonMatrixContraction (As n) (fun x i j=>w i j x) x=src x) →
      ContDiffOn ℝ 2 u (ball z ρ) ∧
        ∀ i j,ActualGraphLocalScalarHolderBound (ball z ρ) α C (fun x=>graphCoreHessian u x i j) := by
  obtain ⟨D,S,hD,hS,η,χ,ηg,χs,⟨K,hK,χH⟩,solve⟩ := actualGraph_normalized_fixed_cutoffs_quantitative α hα hα₁
  let L := (actualSpinCoframe A₀).transpose
  let P := (actualSpinCoframe A₀)⁻¹
  obtain ⟨lk,kl,unit⟩ := actualGraph_positive_cholesky_normalized_frame A₀ sym₀ pos
  let E₀ := actualGraphMatrixCoordinateEquiv L P.transpose lk kl
  let M := ∑ i : Ix3,∑ j : Ix3,|P i j|
  have hM : 0≤M := Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>abs_nonneg (P i j)))
  have pM (i j : Ix3) : |P i j|≤M :=
    (Finset.single_le_sum (fun k _=>abs_nonneg (P i k)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun l _=>abs_nonneg (P k l))) (Finset.mem_univ i))
  have lim (i j : Ix3) : Tendsto (fun n=>(P.transpose*As n z*P) i j) atTop
      (𝓝 ((1:Matrix Ix3 Ix3 ℝ) i j)) := by
    rw [←unit]
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun l _=>((tendsto_finsetSum _ fun k _=> (AL k l).const_mul
      (P.transpose i k))).mul_const (P l j)
  obtain ⟨r,e,hr,he,size,hQ,two,B⟩ := actualGraph_same_Schauder_radius_with_uniform_center_errors
    As A₀ P E₀.toContinuousLinearMap z χ α R M c K K D hα hR hM hc hK hK hD pM unit
    (fun n x hx y hy i j=>by simpa only [dist_eq_norm] using (AH n i j).2 x hx y hy) lim χs χH.1 χH.2
  let q := actualGraph_scaled_inverse_pair L P.transpose lk kl r hr.ne'
  let E := actualGraphMatrixCoordinateEquiv (r • L) (r⁻¹ • P.transpose) q.1 q.2
  let a := actualGraphSchauderAffine z E
  let O := actualGraphAffineBall (0:SpaceModel) 2
  let Q := fun n=>actualGraphNormalizedCoefficient (As n) P E₀.toContinuousLinearMap z r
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
  have aInside (x : SpaceModel) (hx : x∈closedBall (0:SpaceModel) 2) : a x∈ball z R := by
    have B : ‖x‖≤2 := by simpa only [mem_closedBall,dist_zero_right] using hx
    rw [mem_ball,dist_eq_norm,ident,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    calc
      r*‖E₀ x‖ ≤ r*(‖E₀.toContinuousLinearMap‖*‖x‖) :=
        mul_le_mul_of_nonneg_left (E₀.toContinuousLinearMap.le_opNorm x) hr.le
      _ ≤ r*(‖E₀.toContinuousLinearMap‖*2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left B (norm_nonneg _)) hr.le
      _ < R := by nlinarith only [size]
  have aO : MapsTo a O (closedBall z R) :=
    fun _ hx=>ball_subset_closedBall (aInside _ (ball_subset_closedBall hx))
  let c₁ := c*(1+d^α)
  have h₁ : 0≤c₁ := mul_nonneg hc (add_nonneg zero_le_one (Real.rpow_nonneg d₀ _))
  have funH (f : SpaceModel→ℝ) (F : ActualGraphLocalScalarHolderBound (closedBall z R) α c f) :
      ActualGraphLocalScalarHolderBound O α c₁ (f∘a) :=
    actualGraph_Holder_local_scalar_along_affine _ O a f c d α hc d₀ hα.le aO aL F
  let kV := fun j : Ix3=>∑ k : Ix3,|r*L k j| * c₁
  have kV₀ (j : Ix3) : 0≤kV j :=
    Finset.sum_nonneg (fun k _=>mul_nonneg (abs_nonneg (r*L k j)) h₁)
  have eQ (n : ℕ) (x : SpaceModel) : Q n x=P.transpose*As n (a x)*P := by
    unfold Q actualGraphNormalizedCoefficient
    rw [ident]
    rfl
  have HQ (n : ℕ) (i j : Ix3) : ActualGraphLocalScalarHolderBound O α (9*M^2*c₁) (fun x=>Q n x i j) := by
    simp only [eQ]
    exact actualGraph_Holder_local_congruence O α c₁ M h₁ hM P pM (As n∘a)
      (fun k l=>funH (fun x=>As n x k l) (AH n k l)) i j
  have QS (n : ℕ) (x : SpaceModel) (hx : x∈O) (i j : Ix3) : Q n x i j=Q n x j i := by
    have s : (As n (a x)).transpose=As n (a x) :=
      Matrix.ext (fun k l=>sym n _ (aInside _ (ball_subset_closedBall hx)) l k)
    have t : (Q n x).transpose=Q n x := by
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
  let H₀ := 2*D*S*(c'+c'*(c'+c'))
  have H₀p : 0≤H₀ := by dsimp [H₀]; positivity
  obtain ⟨ρ,ρ₀,ηR⟩ := actualGraph_cutoff_all_inverse_points_in_one_plateau z E η ηg
  let M₀ := ‖E.symm.toContinuousLinearMap‖
  have PM (i j : Ix3) : |(E.symm (endUnitAxis j)) i|≤M₀ := by
    have axis : ‖endUnitAxis j‖=1 := by
      rw [endUnitAxis_basis]
      exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one j
    have h := (E.symm.toContinuousLinearMap).le_opNorm (endUnitAxis j)
    rw [axis,mul_one] at h
    have h₂ : |(E.symm (endUnitAxis j)) i|≤‖E.symm (endUnitAxis j)‖ := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (E.symm (endUnitAxis j)) i)
    exact h₂.trans h
  let C := 9*M₀^2*H₀*(1+M₀^α)
  refine ⟨ρ,ρ₀,C,by dsimp only [C,M₀]; positivity,?_⟩
  filter_upwards [B] with n matrixBound
  intro u src v w uH gH vH iu iv iw du dv eq
  let U := u∘a
  let V := fun j x=>∑ k : Ix3,r*L k j*v k (a x)
  let W := fun i j x=>∑ k : Ix3,r*L k j*(∑ l : Ix3,r*L l i*w l k (a x))
  let g := fun x=>r^2*src (a x)
  obtain ⟨_,mU,mV,mW,dU,dV,eqQ⟩ :=
    actualGraph_scaled_affine_ball_weak_equation z R r hr L P.transpose lk kl u src v w (As n)
      iu iv iw du dv eq size
  have H : ActualGraphLocalScalarHolderBound O α c₁ U := funH u uH
  have Hg : ActualGraphLocalScalarHolderBound O α (|r^2| * c₁) g :=
    actualGraph_Holder_local_scalar_scaled O α c₁ (r^2) (src∘a) (funH src gH)
  have HV (j : Ix3) : ActualGraphLocalScalarHolderBound O α (kV j) (V j) :=
    actualGraph_Holder_local_scalar_sum O α Finset.univ (fun k : Ix3=>|r*L k j| * c₁)
      (fun k x=>r*L k j*v k (a x))
      (fun k _=>actualGraph_Holder_local_scalar_scaled O α c₁ (r*L k j) (v k∘a) (funH (v k) (vH k)))
  obtain ⟨cw,hW⟩ := solve U g V W (Q n) c' c' c' c' e c'₀ c'₀ c'₀ c'₀ he hQ two (QS n)
      (push U c₁ (by dsimp only [c']; linarith only [g₀,s₀,q₀]) H)
      (push g _ (by dsimp only [c']; linarith only [h₁,s₀,q₀]) Hg)
      (fun j=>push (V j) _ (by
        have b : kV j≤S₁ := Finset.single_le_sum (fun k _=>kV₀ k) (Finset.mem_univ j)
        dsimp only [c']
        linarith only [b,h₁,g₀,q₀]) (HV j))
      (fun i j=>push _ _ (by dsimp only [c']; linarith only [h₁,g₀,s₀]) (HQ n i j))
      mU mV mW dU dV eqQ matrixBound
  let Z := actualGraphWeakCutValue η (u∘a)
  have G (x : SpaceModel) (hx : x∈ball z ρ) : Z=ᶠ[𝓝 (E.symm (x-z))] u∘a :=
    (ηR x hx).mono (fun y hy=>by
      change η y*u (a y)=u (a y)
      rw [hy,one_mul])
  obtain ⟨CC,HH⟩ := actualGraph_Holder_classical_Hessian_return_same
    (ball z ρ) z E u Z cw α H₀ M₀ hα.le H₀p (norm_nonneg _) hW PM G
  exact ⟨fun x hx=>(CC x hx).contDiffWithinAt,HH⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_original_convergent_coefficients_share_one_Holder_Hessian_price
