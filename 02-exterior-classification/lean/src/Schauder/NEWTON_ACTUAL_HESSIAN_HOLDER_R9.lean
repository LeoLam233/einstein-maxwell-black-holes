import TOD4_SCHAUDER_NEWTON_ACTUAL_FAR_TWO_CENTER_R8

/-! The actual Hessian C^α seminorm. The choice of the common outer
radius encloses both genuine supports and makes its shell error at
most the same s^α as the local price. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNewtonCompensatedHessian (u : SpaceModel→ℝ) (x : SpaceModel) (i j : Ix3) : ℝ :=
  (∫ y,graphNewtonHessian y i j*graphNewtonSubtractedSource u x y)+
    (if i=j then (1/3:ℝ) else 0)*u x

def actualNewtonHolderSeminormConstant (α : ℝ) : ℝ :=
  8*(4:ℝ)^α/α+384*graphNewtonScale*(4*Real.pi)*(2:ℝ)^(α-1)/(1-α)+
    8*graphNewtonScale*(4:ℝ)^α*(4*Real.pi*Real.log 3)+1/3

theorem actualNewton_compensated_Hessian_holder
    (u : SpaceModel→ℝ) (hu : Continuous u) (S α B C : ℝ)
    (hα : 0<α) (hα₁ : α<1) (hB : 0≤B) (hU : ∀ y,|u y|≤B) (hC : 0≤C)
    (hH : ∀ y z,|u y-u z|≤C*‖y-z‖^α) (hSupp : tsupport u⊆closedBall (0:SpaceModel) S)
    (x d : SpaceModel) (i j : Ix3) :
    |actualNewtonCompensatedHessian u x i j-actualNewtonCompensatedHessian u (x+d) i j|≤
      (actualNewtonHolderSeminormConstant α*C+32*graphNewtonScale*(4*Real.pi)*B)*‖d‖^α := by
  by_cases hd : d=0
  · simp [hd,Real.zero_rpow hα.ne']
  let s := ‖d‖
  let P := s^α
  let R := 2*s+1+‖x‖+‖x+d‖+max S 0+s/P
  let A := graphNewtonCenteredOpenClosedAnnulus 0 (2*s) R
  let K := fun y=>graphNewtonHessian y i j
  let N := fun z=>∫ y in closedBall (0:SpaceModel) (2*s),K y*(u (z-y)-u z)
  let F := fun z=>∫ y in A,K y*(u (z-y)-u z)
  have hκ : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  have hs : 0<s := norm_pos_iff.mpr hd
  have hp : 0<P := Real.rpow_pos_of_pos hs _
  have hJ : 0≤s/P := div_nonneg hs.le hp.le
  have M : 0≤max S 0 := le_max_right _ _
  have M' : S≤max S 0 := le_max_left _ _
  have hA : 0<2*s := by positivity
  have hr : 2*s<R := by dsimp only [R]; linarith only [norm_nonneg x,norm_nonneg (x+d),M,hJ]
  have hr₁ : 1≤R := by dsimp only [R]; linarith only [hs,norm_nonneg x,norm_nonneg (x+d),M,hJ]
  have hRx : ‖x‖+S≤R := by dsimp only [R]; linarith only [hs,norm_nonneg (x+d),M',hJ]
  have hRy : ‖x+d‖+S≤R := by dsimp only [R]; linarith only [hs,norm_nonneg x,M',hJ]
  have hRp : s/P≤R-s := by dsimp only [R]; linarith only [hs,norm_nonneg x,norm_nonneg (x+d),M]
  have hRpos : 0<R-s := by linarith only [hs,hr]
  have hRatio : s/(R-s)≤P :=
    (div_le_iff₀ hRpos).2 (((div_le_iff₀ hp).1 hRp).trans_eq (mul_comm _ _))
  have dir (z y : SpaceModel) : |u (z-y)-u z|≤C*‖y‖^α := by
    have h := hH (z-y) z
    rwa [show z-y-z= -y by abel,norm_neg] at h
  have E (z : SpaceModel) (hz : ‖z‖+S≤R) :
      actualNewtonCompensatedHessian u z i j=N z+F z+(if i=j then (1/3:ℝ) else 0)*u z := by
    unfold actualNewtonCompensatedHessian
    rw [actualNewton_compensated_integral_split_at_real_radii u hu.measurable z α (2*s) R S B C
      hα hA hr.le hr₁ hz hSupp hB hU hC (dir z) i j]

  have Hp (z : SpaceModel) : |N z|≤4*C*((4:ℝ)^α*P/α) := by
    have h := (actualNewton_Hessian_near_closed_price u hu.measurable z α (2*s) C hα hA hC (dir z) i j).2
    have hN := norm_integral_le_integral_norm
      (μ:=(volume : Measure SpaceModel).restrict (closedBall 0 (2*s)))
      (fun y=>K y*(u (z-y)-u z))
    simp only [Real.norm_eq_abs] at hN
    refine hN.trans (h.trans_eq ?_)
    rw [show 2*(2*s)=4*s by ring,Real.mul_rpow (by norm_num : (0:ℝ)≤4) hs.le]
  have Hf := actualNewton_far_annuli_two_center_holder u hu x d R α B C hd hr hα.le hα₁
    hB hU hC hH i j
  have Hf' : |F x-F (x+d)|≤
      (384*graphNewtonScale*C)*(4*Real.pi)*((2:ℝ)^(α-1)*P/(1-α))+
        2*(4*graphNewtonScale*C*((4:ℝ)^α*P)*(4*Real.pi*Real.log 3)+
          4*graphNewtonScale*(2*B)*((4*Real.pi)*(2*P))) := by
    refine Hf.trans ?_
    gcongr
    · exact (Real.mul_rpow (by norm_num : (0:ℝ)≤4) hs.le).le
    · rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hRatio (by norm_num)
  let m : ℝ := if i=j then (1/3:ℝ) else 0
  have hm : 0≤m := by dsimp only [m]; split <;> norm_num
  have hm₁ : m≤1/3 := by dsimp only [m]; split <;> norm_num
  have hΔ : |u x-u (x+d)|≤C*P := by
    have h := hH x (x+d)
    rwa [show x-(x+d)= -d by abel,norm_neg] at h
  have hMass : |m*(u x-u (x+d))|≤(1/3)*C*P := by
    rw [abs_mul,abs_of_nonneg hm]
    calc
      _ ≤ (1/3)*(C*P) := mul_le_mul hm₁ hΔ (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  rw [E x hRx,E (x+d) hRy]
  change |(N x+F x+m*u x)-(N (x+d)+F (x+d)+m*u (x+d))|≤_
  rw [show (N x+F x+m*u x)-(N (x+d)+F (x+d)+m*u (x+d))=
    (N x-N (x+d))+(F x-F (x+d))+m*(u x-u (x+d)) by ring]
  have Hn := (abs_sub (N x) (N (x+d))).trans (add_le_add (Hp x) (Hp (x+d)))
  calc
    _ ≤ |N x-N (x+d)|+|F x-F (x+d)|+|m*(u x-u (x+d))| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := (add_le_add (add_le_add Hn Hf') hMass).trans_eq (by
      change _=(actualNewtonHolderSeminormConstant α*C+32*graphNewtonScale*(4*Real.pi)*B)*P
      unfold actualNewtonHolderSeminormConstant
      ring)

theorem actualNewton_smooth_Hessian_holder
    (u : SpaceModel→ℝ) (hu : ContDiff ℝ ∞ u) (hK : HasCompactSupport u)
    (S α B C : ℝ) (hα : 0<α) (hα₁ : α<1) (hB : 0≤B)
    (hU : ∀ y,|u y|≤B) (hC : 0≤C)
    (hH : ∀ y z,|u y-u z|≤C*‖y-z‖^α) (hSupp : tsupport u⊆closedBall (0:SpaceModel) S)
    (x d : SpaceModel) (i j : Ix3) :
    let H := graphDir (endUnitAxis i) (graphDir (endUnitAxis j) (graphNewtonConvolution u))
    |H x-H (x+d)|≤(actualNewtonHolderSeminormConstant α*C+32*graphNewtonScale*(4*Real.pi)*B)*‖d‖^α := by
  intro H
  have E (z : SpaceModel) : H z=actualNewtonCompensatedHessian u z i j :=
    actualNewton_convolution_Hessian_same_source u hu hK z i j
  rw [E x,E (x+d)]
  exact actualNewton_compensated_Hessian_holder u hu.continuous S α B C hα hα₁ hB hU hC hH hSupp x d i j

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_compensated_Hessian_holder
#print axioms EMClassification.Tod4.actualNewton_smooth_Hessian_holder
