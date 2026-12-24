import TOD4_HORIZONTAL_CONTACT_UNIFORM_NEAR_R5
import TOD4_HORIZONTAL_CONTACT_DQ_ACTUAL_BOUND_R5

/-! The actual C30R first-contact supersolution price on one
neighborhood, with a constant uniform in the original four
fields and regular even if p=j=0. This is the source bound
consumed by the rough nonnegative strong minimum principle. -/
namespace EMClassification.Tod4
open Set Filter Function Tod3.PairedGeometry
noncomputable section

theorem actualHorizontalContact_first_near_div_bound
    (m r p j b : ℝ) (X : V3) (hm : 0<m) (hr : 0<r)
    (hR : r=1-(p^2+j^2)/2) (hMass : sq3 X+b^2≤2*m*r) :
    ∃ e>0,∃ C>0,∀ (z : ContactCoeff),dist z (m,m,r,p,j,b,X)<e →
      ∀ (K : M3) (c E B E₁ B₁ dq : V3) (divFlux : ℝ),
        (K,c,E₁,B₁)∈contactUnknownTracefree →
        z.2.1 • c=B+qRaw z.2.2.2.1 z.2.2.2.2.1 E₁ B₁ →
        (2*z.1)⁻¹ • dq =
          z.2.2.1 • E+(1+z.2.1) • pRaw z.2.2.2.1 z.2.2.2.2.1 E₁ B₁+matrixAt K z.2.2.2.2.2.2+
            z.2.2.2.2.2.1 • B+(z.1/2-z.2.1^2/z.1) • cross3 z.2.2.2.2.2.2 c →
        divFlux = -z.1*contactJActual z.1 z.2.1 (sq3 E₁+sq3 B₁) (matrixSq K)
          (dot3 z.2.2.2.2.2.2 (cross3 E₁ B₁)) c E B (pRaw z.2.2.2.1 z.2.2.2.2.1 E₁ B₁) →
        divFlux≤C*sq3 dq := by
  obtain ⟨ξ,hξ,κ,hκ,hLower⟩ := horizontalContact_polynomial_uniform_near m r p j b X hm hr hR hMass
  let e := min ξ (min 1 (min (m/2) (r/2)))
  let M := 3*(|p|+|j|+2)
  let C := M^2/(4*κ*(r/2))
  have hM : 0<M := by
    have hp := abs_nonneg p
    have hj := abs_nonneg j
    dsimp only [M]
    linarith
  refine ⟨e,lt_min hξ (lt_min zero_lt_one (lt_min (half_pos hm) (half_pos hr))),
    C,div_pos (sq_pos_of_pos hM) (by positivity),?_⟩
  rintro ⟨N,m',r',p',j',b',X'⟩ hz K c E B E₁ B₁ dq divFlux hTr hB hE hF
  have hP := hLower _ (hz.trans_le (min_le_left _ _)) _ hTr
  have h1 : e≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : e≤m/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : e≤r/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  simp only [Prod.dist_eq,max_lt_iff,Real.dist_eq] at hz
  have hN₂ := (abs_lt.mp (hz.1.trans_le h2)).1
  have hr₂ := (abs_lt.mp (hz.2.2.1.trans_le h3)).1
  have hN : 0<N := by linarith only [hN₂,hm]
  have hr' : 0<r' := by linarith only [hr₂,hr]
  have hp' : |p'|≤|p|+1 := by
    rw [show p'=p+(p'-p) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (hz.2.2.2.1.trans_le h1).le)
  have hj' : |j'|≤|j|+1 := by
    rw [show j'=j+(j'-j) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (hz.2.2.2.2.1.trans_le h1).le)
  have h := horizontalContact_divergence_quadratic_error N m' r' p' j' b' κ divFlux
    X' c E B E₁ B₁ dq K hN hr' hκ hB hE hP hF
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (norm_sq3_nonneg _)
  have hM' : 3*(|p'|+|j'|)≤M := by
    dsimp only [M]
    linarith only [hp',hj']
  have hM'₂ : (3*(|p'|+|j'|))^2≤M^2 :=
    (sq_le_sq₀ (by positivity) hM.le).mpr hM'
  dsimp only [C]
  apply div_le_div₀ (sq_nonneg _) hM'₂ (by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith only [hr₂]) (by positivity)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHorizontalContact_first_near_div_bound