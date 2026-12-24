import TOD2_NORM_PHYSICAL_PLANE_FINITE_ENERGY_R2
import TOD2_NORM_ACTUAL_RADIAL_GAUGE_CURL_L2_R5
import TOD2_NORM_TRANSVERSE_TRUE_HEIGHT_SMALLNESS

/-! From the actual radial gauge and its actual physical
curl price, absorb the only terms with a horizontal shift
cost. This yields a≤4K(m+P) on that same plane. -/
namespace EMClassification
open Set Filter MeasureTheory
open scoped BigOperators ContDiff
noncomputable section
set_option maxRecDepth 4700
set_option maxHeartbeats 4420000

theorem norm_actual_same_plane_A_price_absorbs_own_curl_error
    (A:NormPlane→NormPlane) (D p:NormPlane→ℝ) (Z δ K:ℝ)
    (z0:0<Z) (d0:0<δ) (k1:1≤K)
    (Areg:ContDiff ℝ 1 A) (gauge:∀x,normDot x (A x)=0)
    (Di:Integrable (fun x=>(D x)^2)) (Pi:Integrable (fun x=>(p x)^2))
    (Ai:Integrable (fun x=>(‖A x‖/normTransverseRadius Z x)^2))
    (small:4*K*Z^(-δ:ℝ)≤1)
    (point:∀x,
      let R := normTransverseRadius Z x
      |killingTailPlanarCurl A x|≤K*(|D x|+|p x|)+K*R^(-δ:ℝ)*(‖A x‖/R)) :
    let R := normTransverseRadius Z
    let m := normPhysicalPlaneL2 D
    let P := normPhysicalPlaneL2 p
    let a := normPhysicalPlaneL2 (fun x=>‖A x‖/R x)
    Integrable (fun x=>(killingTailPlanarCurl A x)^2) ∧ a≤4*K*(m+P) := by
  intro R m P a
  have k0 : 0≤K := (zero_le_one : (0:ℝ)≤1).trans k1
  let V := fun x=>‖A x‖/R x
  let v : Fin 3→NormPlane→ℝ := ![D,p,V]
  let w : Fin 3→ℝ := ![K,K,K*Z^(-δ:ℝ)]
  let Q := killingTailPlanarCurl A
  have cw (i:Fin 3) : 0≤w i := by
    fin_cases i <;> first | exact k0 | exact mul_nonneg k0 (Real.rpow_nonneg z0.le _)
  have cv (i:Fin 3) : Integrable (fun x=>(v i x)^2) := by fin_cases i <;> first | exact Di | exact Pi | exact Ai
  have dA : Continuous (fderiv ℝ A) := (Areg.fderiv_right (m:=0) (by decide)).continuous
  have cQ : Continuous Q :=
    (dA.clm_apply continuous_const).snd.sub (dA.clm_apply continuous_const).fst
  have paid (x:NormPlane) : |Q x|≤∑i:Fin 3,w i*|v i x| := by
    have rpos : 0<R x := norm_transverse_radius_positive Z z0 x
    have V₀ : 0≤V x := div_nonneg (norm_nonneg _) rpos.le
    have small₁ : (R x)^(-δ:ℝ)≤Z^(-δ:ℝ) :=
      Real.rpow_le_rpow_of_nonpos z0 ((le_abs_self Z).trans (norm_original_transverse_radius_covers_both_coordinates Z x).1) (neg_nonpos.mpr d0.le)
    have W := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small₁ k0) V₀
    have hpoint := point x
    change |Q x|≤K*(|D x|+|p x|)+K*(R x)^(-δ:ℝ)*V x at hpoint
    simp only [v,w,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Matrix.cons_val_zero,Fin.isValue]
    change |Q x|≤K*|D x|+(K*|p x|+K*Z^(-δ:ℝ)*|V x|)
    rw [abs_of_nonneg V₀]
    linarith only [hpoint,W]
  obtain ⟨qi,Qp⟩ := norm_physical_plane_finite_price v w Q cw cQ.aestronglyMeasurable cv paid
  have Step := (norm_actual_radial_gauge_L2_paid_by_true_curl A Areg gauge Z z0 qi).2
  have triangle : a≤normPhysicalPlaneL2 Q := Real.sqrt_le_sqrt Step
  have B₀ : 0≤a := norm_physical_plane_l2_nonneg _
  have B₁ : 0≤m := norm_physical_plane_l2_nonneg _
  have B₂ : 0≤P := norm_physical_plane_l2_nonneg _
  have eZ : 0≤Z^(-δ:ℝ) := Real.rpow_nonneg z0.le _
  have r : Real.sqrt (3:ℝ)≤2 := (Real.sqrt_le_sqrt (show (3:ℝ)≤4 by norm_num)).trans_eq (by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)])
  have B : a≤2*(K*m+K*P+K*Z^(-δ:ℝ)*a) := by
    have H : normPhysicalPlaneL2 Q≤Real.sqrt 3*(K*m+K*P+K*Z^(-δ:ℝ)*a) := by
      simpa [v,w,Fin.sum_univ_succ,m,P,a,V,add_assoc] using Qp
    exact triangle.trans (H.trans (mul_le_mul_of_nonneg_right r (by positivity)))
  have self := mul_le_mul_of_nonneg_right small B₀
  refine ⟨qi,?_⟩
  nlinarith only [B,self,B₀]

end
end EMClassification
#print axioms EMClassification.norm_actual_same_plane_A_price_absorbs_own_curl_error
