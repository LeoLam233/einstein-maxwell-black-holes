import TOD2_NORM_TRANSVERSE_FIELD_SQUARE_INTEGRABILITY_R4
import TOD2_NORM_TRUE_PLANE_MAXWELL_U_ABSORPTION_R3
import TOD2_NORM_TRANSVERSE_TRUE_HEIGHT_SMALLNESS
import TOD2_NORM_PHYSICAL_TWIST_ON_SAME_PLANAR_SECTION_R6

/-! The same actual transverse field pays U from the
pointwise helicity price. Integrability, the contribution
at infinity, and P² are proved from the genuine radial
rates, not additional inputs to the absorber. -/
namespace EMClassification
open Set Filter Function MeasureTheory Tod4
open scoped Topology ContDiff ComplexConjugate
noncomputable section
set_option maxRecDepth 4750
set_option maxHeartbeats 4500000

theorem norm_same_graph_Maxwell_U_with_integrability_and_boundary
    (Z δ K C:ℝ) (hZ:1≤Z) (d0:0<δ) (k0:0≤K) (c0:0≤C)
    (small:8*(C*Z^(-δ/2:ℝ))^2≤1)
    (φ:NormPlane→ℂ) (W:SectionCovector NormPlane) (f:NormPlane→ℝ) (A:NormPlane→NormPlane)
    (hφ:ContDiff ℝ 2 φ) (hW:Differentiable ℝ W)
    (cf:Continuous f) (ca:Continuous A)
    (fp:∀x,0<f x) (fb:∀x,f x≤K)
    (source:∀x u v,sectionExteriorAt W x u v=4*(star (fderiv ℝ φ x u)*fderiv ℝ φ x v).im)
    (Aprice:∀x,‖A x‖≤K*(normTransverseRadius Z x)^(-δ:ℝ))
    (Wprice:∀x,∀u∈({(1,0),(0,1)}:Set NormPlane),|W x u|≤K*(normTransverseRadius Z x)^(-1-δ:ℝ))
    (Gprice:∀x,∀u∈({(1,0),(0,1)}:Set NormPlane),
      ‖fderiv ℝ φ x u‖≤K*(normTransverseRadius Z x)^(-1-δ/2:ℝ))
    (helicity:∀x,
      let R:=normTransverseRadius Z x
      ‖normTransversePhi₁ φ x+Complex.I*normTransversePhi₂ φ x‖≤C*Z^(-δ/2:ℝ)*
        (R^(-1-δ/2:ℝ)*Real.sqrt (f x)+‖A x‖/R+‖normTransversePhi₁ φ x‖+‖normTransversePhi₂ φ x‖)) :
    let R := normTransverseRadius Z
    let p := fun x=>R x^(-1-δ/2:ℝ)*Real.sqrt (f x)
    let a := fun x=>‖A x‖/R x
    let U₂ := (∫x,Complex.normSq (normTransversePhi₁ φ x))+(∫x,Complex.normSq (normTransversePhi₂ φ x))
    (∫x,p x^2)=(∫x,f x*R x^(-2-δ:ℝ)) ∧
      0<(∫x,p x^2) ∧
      Real.sqrt U₂≤3*C*Z^(-δ/2:ℝ)*(Real.sqrt (∫x,p x^2)+Real.sqrt (∫x,a x^2)) := by
  intro R p a U₂
  have z0 : 0<Z := zero_lt_one.trans_le hZ
  have r0 (x:NormPlane) : 0<R x := norm_transverse_physical_radius_pos Z z0 x
  let Ω := normSameSectionTwist W
  have cw : Differentiable ℝ Ω := fun x=>
    ((ContinuousLinearMap.apply ℝ ℝ ((1,0):NormPlane)).differentiableAt.comp x (hW x)).prodMk
      ((ContinuousLinearMap.apply ℝ ℝ ((0,1):NormPlane)).differentiableAt.comp x (hW x))
  have Hφ := (hφ.fderiv_right (m:=1) (by decide)).continuous
  have q₁ : Continuous (normTransversePhi₁ φ) :=
    (ContinuousLinearMap.apply ℝ ℂ ((1,0):NormPlane)).continuous.comp Hφ
  have q₂ : Continuous (normTransversePhi₂ φ) :=
    (ContinuousLinearMap.apply ℝ ℂ ((0,1):NormPlane)).continuous.comp Hφ
  obtain ⟨i₁,i₂,i₃⟩ := norm_transverse_actual_three_Maxwell_integrals Z δ K K hZ d0 k0 k0 φ q₁ q₂
    (fun x=>Gprice x (1,0) (by simp)) (fun x=>Gprice x (0,1) (by simp))
  have same (x:NormPlane) : normDiv (fun y=>((Ω y).2,-(Ω y).1)) x=
      4*((starRingEnd ℂ) (normTransversePhi₁ φ x)*normTransversePhi₂ φ x).im := by
    rw [norm_same_section_twist_curl_eq_exterior W x (hW x)]
    exact source x (1,0) (0,1)
  have bd (x:NormPlane) (r:ℝ) (hr:1≤r) (hx:r≤‖x‖) (u:NormPlane)
      (hu:u∈({(1,0),(0,1)}:Set NormPlane)) : |W x u|≤K*r^(-1-δ:ℝ) :=
    (Wprice x u hu).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hr)
        (hx.trans (norm_original_transverse_radius_covers_both_coordinates Z x).2) (by linarith only [d0])) k0)
  have tail (r:ℝ) (hr:1≤r) (u:ℝ) (_:u∈Icc (-r) r) :
      |(Ω (r,u)).2|≤K*r^(-1-δ:ℝ) ∧ |(Ω (-r,u)).2|≤K*r^(-1-δ:ℝ) ∧
      |(Ω (u,r)).1|≤K*r^(-1-δ:ℝ) ∧ |(Ω (u,-r)).1|≤K*r^(-1-δ:ℝ) := by
    have vr : 0≤r := zero_le_one.trans hr
    have tr (p:NormPlane) : |p.1|≤‖p‖ := by rw [Prod.norm_def,←Real.norm_eq_abs];exact le_max_left _ _
    have ts (p:NormPlane) : |p.2|≤‖p‖ := by rw [Prod.norm_def,←Real.norm_eq_abs];exact le_max_right _ _
    exact ⟨bd (r,u) r hr (by
         have h := tr (r,u)
         change |r|≤_ at h
         rw [abs_of_nonneg vr] at h
         exact h) (0,1) (by simp),
      bd (-r,u) r hr (by
         have h := tr (-r,u)
         change |-r|≤_ at h
         rw [abs_neg,abs_of_nonneg vr] at h
         exact h) (0,1) (by simp),
      bd (u,r) r hr (by
         have h := ts (u,r)
         change |r|≤_ at h
         rw [abs_of_nonneg vr] at h
         exact h) (1,0) (by simp),
      bd (u,-r) r hr (by
         have h := ts (u,-r)
         change |-r|≤_ at h
         rw [abs_neg,abs_of_nonneg vr] at h
         exact h) (1,0) (by simp)⟩
  have energy := killingTail_same_transverse_Maxwell_energy φ Ω cw i₁ i₂ i₃ same δ K d0 k0 tail
  have ps (x:NormPlane) : p x^2=f x*R x^(-2-δ:ℝ) := by
    unfold p
    rw [mul_pow,Real.sq_sqrt (fp x).le,norm_transverse_exact_square_weight Z δ z0]
    ring
  obtain ⟨pin,pok⟩ := norm_transverse_positive_actual_weighted_lapse Z δ K hZ d0 k0 f cf fp fb
  have pi : Integrable (fun x=>p x^2) := by simpa only [ps] using pin
  have ai : Integrable (fun x=>a x^2) := by
    apply norm_transverse_real_square_integrable Z (2*δ) K hZ (by positivity) k0 a
    · exact ca.norm.div (norm_transverse_physical_radius_continuous Z) (fun y=>(r0 y).ne')
    · intro x
      have a0 : 0≤a x := div_nonneg (norm_nonneg _) (r0 x).le
      rw [abs_of_nonneg a0]
      unfold a
      refine (div_le_div_of_nonneg_right (Aprice x) (r0 x).le).trans_eq ?_
      rw [mul_div_assoc,div_eq_mul_inv,←Real.rpow_neg_one,←Real.rpow_add (r0 x)]
      congr 2
      ring
  refine ⟨integral_congr_ae (Eventually.of_forall ps),by simpa only [ps] using pok,?_⟩
  apply norm_same_actual_plane_U_pays_P_and_radial_error φ p a C (Z^(-δ/2:ℝ)) c0
    (Real.rpow_nonneg z0.le _) small pi ai i₁ i₂ i₃ energy
  intro x
  have p0 : 0≤p x := mul_nonneg (Real.rpow_nonneg (r0 x).le _) (Real.sqrt_nonneg _)
  have a0 : 0≤a x := div_nonneg (norm_nonneg _) (r0 x).le
  rw [abs_of_nonneg p0,abs_of_nonneg a0]
  exact helicity x

end
end EMClassification
#print axioms EMClassification.norm_same_graph_Maxwell_U_with_integrability_and_boundary
