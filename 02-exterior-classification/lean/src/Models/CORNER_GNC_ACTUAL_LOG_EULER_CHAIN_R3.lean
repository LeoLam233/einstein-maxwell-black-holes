import TOD2_CORNER_GNC_ACTUAL_QUADRANT_FIELD_CHANGE_R2

/-! Actual log/product chain rule before estimating Taylor words.
A∂A is κ⁻¹∂v+r∂r and B∂B is r∂r, on the same positive
quadrant and with all label variables held fixed. -/
namespace EMClassification.WedgeEdge
open scoped ContDiff
noncomputable section
set_option autoImplicit false

def gncLogProductPoint (κ A B:ℝ) : ℝ×ℝ :=
  (Real.log A/κ,κ*A*B/2)

theorem gnc_actual_log_product_curve
    (κ A B a b:ℝ) (κ₀:κ≠0) (A₀:0<A) :
    HasDerivAt (fun t:ℝ=>gncLogProductPoint κ (A+t*a) (B+t*b))
      (a/(κ*A),κ/2*(B*a+A*b)) 0 := by
  obtain ⟨V,R⟩ := gnc_actual_quadrant_v_r_velocity κ A B a b κ₀ A₀
  exact V.prodMk R

theorem gnc_actual_log_product_pays_both_Euler_words
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F:(ℝ×ℝ)→E) (κ A B:ℝ) (κ₀:κ≠0) (A₀:0<A)
    (D:DifferentiableAt ℝ F (gncLogProductPoint κ A B)) :
    let d := fderiv ℝ F (gncLogProductPoint κ A B)
    A • deriv (fun a=>F (gncLogProductPoint κ (A+a) B)) 0=
      κ⁻¹ • d (1,0)+(κ*A*B/2) • d (0,1) ∧
    B • deriv (fun b=>F (gncLogProductPoint κ A (B+b))) 0=
      (κ*A*B/2) • d (0,1) := by
  let d := fderiv ℝ F (gncLogProductPoint κ A B)
  have hA := gnc_actual_log_product_curve κ A B 1 0 κ₀ A₀
  have hB := gnc_actual_log_product_curve κ A B 0 1 κ₀ A₀
  have D₁ : HasFDerivAt F d (gncLogProductPoint κ (A+0*1) (B+0*0)) := by simpa using D.hasFDerivAt
  have D₂ : HasFDerivAt F d (gncLogProductPoint κ (A+0*0) (B+0*1)) := by simpa using D.hasFDerivAt
  have U : HasDerivAt (fun a=>F (gncLogProductPoint κ (A+a) B))
      (d (1/(κ*A),κ/2*B)) 0 := by
    simpa only [zero_mul,mul_zero,mul_one,add_zero,zero_add,Function.comp_def] using
      D₁.comp_hasDerivAt 0 hA
  have V : HasDerivAt (fun b=>F (gncLogProductPoint κ A (B+b)))
      (d (0,κ/2*A)) 0 := by
    simpa only [zero_mul,mul_zero,mul_one,add_zero,zero_add,zero_div,Function.comp_def] using
      D₂.comp_hasDerivAt 0 hB
  change A • deriv _ 0=κ⁻¹ • d (1,0)+(κ*A*B/2) • d (0,1) ∧
    B • deriv _ 0=(κ*A*B/2) • d (0,1)
  rw [U.deriv,V.deriv]
  have a : A • (1/(κ*A),κ/2*B)=κ⁻¹ • ((1,0):ℝ×ℝ)+(κ*A*B/2) • ((0,1):ℝ×ℝ) := by
    apply Prod.ext
    · change A*(1/(κ*A))=κ⁻¹*1+κ*A*B/2*0
      field_simp [κ₀,A₀.ne']; ring
    · change A*(κ/2*B)=κ⁻¹*0+κ*A*B/2*1
      ring
  have b : B • ((0,κ/2*A):ℝ×ℝ)=(κ*A*B/2) • ((0,1):ℝ×ℝ) := by
    apply Prod.ext
    · simp
    · change B*(κ/2*A)=(κ*A*B/2)*1
      ring
  constructor
  · rw [←d.map_smul,a,d.map_add,d.map_smul,d.map_smul]
  · rw [←d.map_smul,b,d.map_smul]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_log_product_curve
#print axioms EMClassification.WedgeEdge.gnc_actual_log_product_pays_both_Euler_words
