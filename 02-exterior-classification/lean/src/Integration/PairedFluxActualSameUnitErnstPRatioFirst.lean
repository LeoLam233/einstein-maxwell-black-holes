import integration_tod3.PairedFluxActualMovingErnstGermRead
import integration_tod3.RestActualMassUnitErnstFirstSlots

/-! True ordinary Cartesian complex first jets of E,Φ become actual
P₂,b,C first jets on the same normalized harmonic cut. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function RestHarmonic RestNewton Tod4
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000

def actualWeakErnstU (E : SpaceModel→ℂ) (x : SpaceModel) : ℂ :=
  (1-E x)/2

def actualWeakErnstP (E : SpaceModel→ℂ) (x : SpaceModel) : ℂ :=
  (actualWeakErnstU E x)⁻¹-1

def actualWeakErnstC (E Φ : SpaceModel→ℂ) (x : SpaceModel) : ℂ :=
  Φ x/actualWeakErnstU E x

theorem actual_complex_tendsto_zero_from_same_real_rows
    {X : Type*} {l : Filter X} (f : X→ℂ)
    (hR : Tendsto (fun x=>(f x).re) l (𝓝 0))
    (hI : Tendsto (fun x=>(f x).im) l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  have A := Complex.continuous_ofReal.continuousAt.tendsto.comp hR
  have B := Complex.continuous_ofReal.continuousAt.tendsto.comp hI
  have H := A.add (B.const_mul Complex.I)
  simp only [Complex.ofReal_zero,mul_zero,add_zero] at H
  exact H.congr (fun x=>by
    apply Complex.ext <;> simp)

theorem actual_outer_complex_written_direction_projects
    (f : SpaceModel→ℂ) (x v : SpaceModel) (d : DifferentiableAt ℝ f x) :
    ((fderiv ℝ f x) v).re=graphDir v (fun y=>(f y).re) x ∧
    ((fderiv ℝ f x) v).im=graphDir v (fun y=>(f y).im) x := by
  have R := (Complex.reCLM.hasFDerivAt.comp x d.hasFDerivAt).fderiv
  have I := (Complex.imCLM.hasFDerivAt.comp x d.hasFDerivAt).fderiv
  unfold graphDir
  exact ⟨(congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L v) R).symm,
    (congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L v) I).symm⟩

theorem actual_outer_graphDir_of_complex_affine_line
    (f : SpaceModel→ℂ) (x v : SpaceModel) (d : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ=>f (x+t • v)) ((fderiv ℝ f x) v) 0 := by
  have L : HasDerivAt (fun t : ℝ=>x+t • v) v 0 := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x)
  have fD : DifferentiableAt ℝ f (x+(0:ℝ) • v) := by simpa only [zero_smul,add_zero] using d
  have H := fD.hasFDerivAt.comp_hasDerivAt 0 L
  simpa only [zero_smul,add_zero,Function.comp_def] using H

theorem actual_outer_P_ratio_cartesian_first_from_same_unit_potentials
    (E Φ : SpaceModel→ℂ) (x : ℝ→SpaceModel) (i : Ix3) (β : ℂ)
    (rad : ∀ᶠ r in atTop,‖x r‖=r)
    (diff : ∀ᶠ r in atTop,DifferentiableAt ℝ E (x r) ∧ DifferentiableAt ℝ Φ (x r))
    (vE : Tendsto (fun r : ℝ=>(r:ℂ)*(E (x r)-1)) atTop (𝓝 (-2)))
    (vΦ : Tendsto (fun r : ℝ=>(r:ℂ)*Φ (x r)) atTop (𝓝 β))
    (jE : Tendsto (fun r : ℝ=>(r:ℂ)^2*(fderiv ℝ E (x r)) (endUnitAxis i)-
      2*(((x r) i/r:ℝ):ℂ)) atTop (𝓝 0))
    (jΦ : Tendsto (fun r : ℝ=>(r:ℂ)^2*(fderiv ℝ Φ (x r)) (endUnitAxis i)+
      β*(((x r) i/r:ℝ):ℂ)) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ=>(fderiv ℝ (actualWeakErnstP E) (x r)) (endUnitAxis i)-
      (((x r) i/r:ℝ):ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun r : ℝ=>(r:ℂ)*(fderiv ℝ (actualWeakErnstC E Φ) (x r)) (endUnitAxis i))
      atTop (𝓝 0) := by
  let e := endUnitAxis i
  let U := actualWeakErnstU E
  let P := actualWeakErnstP E
  let C := actualWeakErnstC E Φ
  let line (r t : ℝ) := x r+t • e
  let angle (r : ℝ) : ℂ := (((x r) i/r : ℝ):ℂ)
  let u (r : ℝ) := -(fderiv ℝ E (x r)) e/2
  let φ (r : ℝ) := (fderiv ℝ Φ (x r)) e
  have Uv : Tendsto (fun r : ℝ=>(r:ℂ)*U (x r)) atTop (𝓝 1) := by
    have H := vE.const_mul (-1/2:ℂ)
    rw [show (-1/2:ℂ)*(-2)=1 by norm_num] at H
    exact H.congr (fun r=>by
      unfold U actualWeakErnstU
      ring)
  have Uj : Tendsto (fun r : ℝ=>(r:ℂ)^2*u r+angle r) atTop (𝓝 0) := by
    have H := jE.const_mul (-1/2:ℂ)
    rw [mul_zero] at H
    exact H.congr (fun r=>by
      unfold u angle e
      ring)
  have angle₁ : ∀ᶠ r in atTop,‖angle r‖≤(1:ℝ) := by
    filter_upwards [rad,eventually_ge_atTop (1:ℝ)] with r hr h
    unfold angle
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (zero_lt_one.trans_le h),
      div_le_iff₀ (zero_lt_one.trans_le h),one_mul]
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (x r) i).trans_eq hr
  have Z (r : ℝ) : line r 0=x r := by simp [line]
  have U₀ : ∀ᶠ r in atTop,U (x r)≠0 :=
    (Uv.eventually_ne (one_ne_zero : (1:ℂ)≠0)).mono fun _ h=>right_ne_zero_of_mul h
  have G (r : ℝ) (d : DifferentiableAt ℝ E (x r)) :
      HasDerivAt (U ∘ line r) (u r) 0 := by
    have A := actual_outer_graphDir_of_complex_affine_line E (x r) e d
    have B := (A.const_sub (1:ℂ)).div_const 2
    exact B
  have pD (r : ℝ) (d : DifferentiableAt ℝ E (x r)) (h : U (x r)≠0) :
      DifferentiableAt ℝ P (x r) := by
    have Ud : DifferentiableAt ℝ U (x r) := by
      have D : DifferentiableAt ℝ (fun y=>(2:ℝ)⁻¹ • ((1:ℂ)-E y)) (x r) :=
        (d.const_sub (1:ℂ)).const_smul ((2:ℝ)⁻¹)
      have K : (fun y=>(2:ℝ)⁻¹ • ((1:ℂ)-E y))=U := by
        funext y
        unfold U actualWeakErnstU
        rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,div_eq_mul_inv,mul_comm]
      rwa [K] at D
    exact (Ud.inv h).sub_const 1
  have cD (r : ℝ) (d : DifferentiableAt ℝ E (x r)) (f : DifferentiableAt ℝ Φ (x r))
      (h : U (x r)≠0) : DifferentiableAt ℝ C (x r) := by
    have Ud : DifferentiableAt ℝ U (x r) := by
      have D : DifferentiableAt ℝ (fun y=>(2:ℝ)⁻¹ • ((1:ℂ)-E y)) (x r) :=
        (d.const_sub (1:ℂ)).const_smul ((2:ℝ)⁻¹)
      have K : (fun y=>(2:ℝ)⁻¹ • ((1:ℂ)-E y))=U := by
        funext y
        unfold U actualWeakErnstU
        rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,div_eq_mul_inv,mul_comm]
      rwa [K] at D
    change DifferentiableAt ℝ (fun y=>Φ y/U y) (x r)
    simp only [div_eq_mul_inv]
    exact f.mul (Ud.inv h)
  obtain ⟨L,R⟩ := actual_outer_moving_germ_supplies_first_reciprocal_ratio_rows id
    (fun r=>U ∘ line r) (fun r=>Φ ∘ line r) u φ angle β 1 (by
      filter_upwards [diff,U₀,eventually_ge_atTop (1:ℝ)] with r d h rp
      have Du := G r d.1
      have Hv : (U ∘ line r) 0≠0 := by simpa only [Function.comp_apply,Z] using h
      exact ⟨zero_lt_one.trans_le rp,Hv,Du,
        actual_outer_graphDir_of_complex_affine_line Φ (x r) e d.2,Du.differentiableAt.inv Hv⟩)
    (by simpa only [Function.comp_apply,Z,id_eq] using Uv)
    (by simpa only [Function.comp_apply,Z,id_eq] using vΦ) Uj jΦ angle₁
  constructor
  · apply L.congr'
    filter_upwards [diff,U₀] with r d h
    have H := (actual_outer_graphDir_of_complex_affine_line P (x r) e (pD r d.1 h)).deriv
    change deriv (fun t=>((U ∘ line r) t)⁻¹-1) 0=(fderiv ℝ P (x r)) e at H
    rw [H]
  · apply R.congr'
    filter_upwards [diff,U₀] with r d h
    have H := (actual_outer_graphDir_of_complex_affine_line C (x r) e (cD r d.1 d.2 h)).deriv
    change deriv (fun t=>(Φ ∘ line r) t/(U ∘ line r) t) 0=(fderiv ℝ C (x r)) e at H
    rw [H]
    rfl

#print axioms actual_complex_tendsto_zero_from_same_real_rows
#print axioms actual_outer_complex_written_direction_projects
#print axioms actual_outer_graphDir_of_complex_affine_line
#print axioms actual_outer_P_ratio_cartesian_first_from_same_unit_potentials
end
end EMClassification.Tod3.SwitchedFlux