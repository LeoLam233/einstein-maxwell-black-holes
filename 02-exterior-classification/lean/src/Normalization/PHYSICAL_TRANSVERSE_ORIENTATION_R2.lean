import TOD2_NORM_TRANSVERSE_ACTUAL_GRAM_ROOT_R3

/-! Orientation of the same real transverse pair. The
canonical three-dimensional determinant is b(Y)/b_z,
and the positive Gram normalization gives a positive
multiplicative determinant. -/
namespace EMClassification
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4120
set_option maxHeartbeats 1650000

theorem norm_transverse_raw_oriented_spatial_frame_det
    (b₁ b₂ B y₁ y₂ y₃ : ℝ) (hB : B≠0) :
    (!![y₁,1,0;y₂,0,1;y₃,-(b₁/B),-(b₂/B)] : Matrix (Fin 3) (Fin 3) ℝ).det=
      (b₁*y₁+b₂*y₂+B*y₃)/B := by
  rw [Matrix.det_fin_three]
  norm_num
  field_simp [hB]

theorem norm_transverse_Gram_inverseRoot_determinant_positive
    (a b c : ℝ) (ha : 0<a) (hc : 0<c) (hd : 0<a*c-b^2) :
    (normTransverseGramInverseRoot a b c).det=(normTransverseGramDiscriminant a b c)⁻¹ ∧
    0<(normTransverseGramInverseRoot a b c).det := by
  let s := normTransverseGramDiscriminant a b c
  let t := normTransverseGramTraceRoot a b c
  have S : 0<s := Real.sqrt_pos.mpr hd
  have T₀ : 0<a+c+2*s := by positivity
  have T : 0<t := Real.sqrt_pos.mpr T₀
  have s₂ : s^2=a*c-b^2 := Real.sq_sqrt hd.le
  have t₂ : t^2=a+c+2*s := Real.sq_sqrt T₀.le
  have leg : (c+s)*(a+s)-b^2=s*t^2 := by
    have eq := congrArg (fun x:ℝ=>s*x) t₂
    nlinarith only [s₂,eq]
  have F : (normTransverseGramInverseRoot a b c).det=s⁻¹ := by
    rw [Matrix.det_fin_two]
    change ((s*t)⁻¹*(c+s))*((s*t)⁻¹*(a+s))-((s*t)⁻¹*(-b))*((s*t)⁻¹*(-b))=s⁻¹
    rw [show ((s*t)⁻¹*(c+s))*((s*t)⁻¹*(a+s))-((s*t)⁻¹*(-b))*((s*t)⁻¹*(-b))=
      ((s*t)⁻¹)^2*((c+s)*(a+s)-b^2) by ring,leg]
    field_simp [S.ne',T.ne']
  exact ⟨F,F.symm ▸ inv_pos.mpr S⟩

end
end EMClassification
#print axioms EMClassification.norm_transverse_raw_oriented_spatial_frame_det
#print axioms EMClassification.norm_transverse_Gram_inverseRoot_determinant_positive

