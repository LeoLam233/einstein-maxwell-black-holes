import TOD2_NORM_PHYSICAL_PLANE_FINITE_ENERGY_R2
import TOD2_NORM_TRANSVERSE_TRUE_HEIGHT_SMALLNESS
import TOD2_NORM_TRANSVERSE_REMAINDER_POINTWISE_R5
import Mathlib.Data.Fin.VecNotation

/-! Same plane, same physical R, same mixed remainder. Integrate
the actual pointwise L549 cost from the measured twist formulas.
The two smallness orders remain distinct uniformly in Z. -/
namespace EMClassification
open Set Filter MeasureTheory
open scoped BigOperators
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 2000000

theorem norm_actual_mixed_remainder_entire_plane_price
    (Z δ K : ℝ) (hZ : 0<Z) (hδ : 0<δ) (hK : 1≤K)
    (rem A grad : NormPlane→NormPlane) (D G f U : NormPlane→ℝ)
    (remC : Continuous rem)
    (hU : Integrable (fun x=>(U x)^2))
    (hD : Integrable (fun x=>(D x)^2))
    (hA : Integrable (fun x=>(‖A x‖/normTransverseRadius Z x)^2))
    (hg : Integrable (fun x=>‖grad x‖^2))
    (hG : Integrable (fun x=>(G x)^2))
    (hf : Integrable (fun x=>(f x/normTransverseRadius Z x)^2))
    (point : ∀x,
      let R := normTransverseRadius Z x
      let H := |D x|+(|(A x).1|/R+|(A x).2|/R)+
        (|(grad x).1|+|(grad x).2|)+|G x|+|f x|/R
      let B := 12*(K*K*R^(-δ:ℝ))*H+K*R^(-δ/2:ℝ)*|U x|
      R*|(rem x).1|≤B ∧ R*|(rem x).2|≤B) :
    let R := normTransverseRadius Z
    let ε := Z^(-δ/2:ℝ)
    let F := fun x=>R x*‖rem x‖
    Integrable (fun x=>(F x)^2) ∧
      normPhysicalPlaneL2 F ≤
        Real.sqrt 6*(K*ε*normPhysicalPlaneL2 U+
          12*K^2*ε^2*(normPhysicalPlaneL2 D+
            2*normPhysicalPlaneL2 (fun x=>‖A x‖/R x)+
            2*normPhysicalPlaneL2 (fun x=>‖grad x‖)+
            normPhysicalPlaneL2 G+normPhysicalPlaneL2 (fun x=>f x/R x))) := by
  intro R ε F
  have K0 : 0≤K := by linarith
  have E0 : 0≤ε := Real.rpow_nonneg hZ.le _
  let e := 12*K^2*ε^2
  have e0 : 0≤e := by unfold e;positivity
  let v : Fin 6→NormPlane→ℝ :=
    ![U,D,(fun x=>‖A x‖/R x),(fun x=>‖grad x‖),G,(fun x=>f x/R x)]
  let c : Fin 6→ℝ := ![K*ε,e,2*e,2*e,e,e]
  have vc (i : Fin 6) : Integrable (fun x=>(v i x)^2) := by
    fin_cases i <;> first | exact hU | exact hD | exact hA | exact hg | exact hG | exact hf
  have cc (i : Fin 6) : 0≤c i := by
    fin_cases i <;> norm_num [c] <;> positivity
  have cF : Continuous F := (norm_transverse_physical_radius_continuous Z).mul remC.norm
  have price (x : NormPlane) : |F x|≤∑i,c i*|v i x| := by
    have rad : 0<R x := norm_transverse_physical_radius_pos Z hZ x
    have small := norm_original_transverse_all_plane_epsilon Z δ hZ hδ x
    let H := |D x|+(|(A x).1|/R x+|(A x).2|/R x)+
      (|(grad x).1|+|(grad x).2|)+|G x|+|f x|/R x
    have H0 : 0≤H := by unfold H;positivity
    have h1 : |(A x).1|≤‖A x‖ := by rw [←Real.norm_eq_abs,Prod.norm_def];exact le_max_left _ _
    have h2 : |(A x).2|≤‖A x‖ := by rw [←Real.norm_eq_abs,Prod.norm_def];exact le_max_right _ _
    have g1 : |(grad x).1|≤‖grad x‖ := by rw [←Real.norm_eq_abs,Prod.norm_def];exact le_max_left _ _
    have g2 : |(grad x).2|≤‖grad x‖ := by rw [←Real.norm_eq_abs,Prod.norm_def];exact le_max_right _ _
    have Q₁ := div_le_div_of_nonneg_right h1 rad.le
    have Q₂ := div_le_div_of_nonneg_right h2 rad.le
    have Htop : H≤|D x|+2*(‖A x‖/R x)+2*‖grad x‖+|G x|+|f x|/R x := by
      dsimp only [H]
      linarith only [Q₁,Q₂,g1,g2]
    let B := 12*(K*K*(R x)^(-δ:ℝ))*H+K*(R x)^(-δ/2:ℝ)*|U x|
    have sub₁ : |(rem x).1|≤B/R x := by
      rw [le_div_iff₀ rad,mul_comm]
      exact (point x).1
    have sub₂ : |(rem x).2|≤B/R x := by
      rw [le_div_iff₀ rad,mul_comm]
      exact (point x).2
    have RF : R x*‖rem x‖≤B := by
      rw [mul_comm]
      apply (le_div_iff₀ rad).1
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      exact max_le sub₁ sub₂
    have main : 12*(K*K*(R x)^(-δ:ℝ))*H ≤ e*H := by
      calc
        _=(12*(K*K)*(R x)^(-δ:ℝ))*H := by ring
        _≤(12*(K*K)*ε^2)*H := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left small.2 (by positivity)) H0
        _=e*H := by dsimp only [e];ring
    have low : K*(R x)^(-δ/2:ℝ)*|U x|≤K*ε*|U x| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small.1 K0) (abs_nonneg _)
    have A0 : 0≤‖A x‖/R x := div_nonneg (norm_nonneg _) rad.le
    have B₁ := mul_le_mul_of_nonneg_left Htop e0
    have id₀ : |f x/R x|=|f x|/R x := by rw [abs_div,abs_of_pos rad]
    rw [abs_of_nonneg (mul_nonneg rad.le (norm_nonneg _))]
    change R x*‖rem x‖≤_
    refine RF.trans ?_
    simp [c,v,Fin.sum_univ_succ,abs_of_nonneg A0,abs_of_nonneg (norm_nonneg (grad x)),id₀]
    dsimp only [B] at ⊢
    nlinarith only [main,low,B₁]
  obtain ⟨I,J⟩ := norm_physical_plane_finite_price v c F cc cF.aestronglyMeasurable vc price
  refine ⟨I,J.trans_eq ?_⟩
  simp [c,v,Fin.sum_univ_succ,e]
  ring

end
end EMClassification
#print axioms EMClassification.norm_actual_mixed_remainder_entire_plane_price

