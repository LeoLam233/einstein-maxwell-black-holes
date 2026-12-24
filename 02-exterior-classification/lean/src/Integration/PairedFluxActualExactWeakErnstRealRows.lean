import integration_tod3.PairedFluxActualSameUnitErnstPRatioFirst

/-! Exact weak values and all four real first rows on the same
unit-mass E,Φ chart. In particular b/r→0 (not assumed b bounded),
C→β, and b/m→0 once the same m/r tends to one. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function RestHarmonic RestNewton Tod4
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000

theorem actual_outer_same_weak_Ernst_values
    (E Φ : SpaceModel→ℂ) (x : ℝ→SpaceModel) (m : ℝ→ℝ) (β : ℂ)
    (e : Tendsto (fun r : ℝ=>(r:ℂ)*(E (x r)-1)) atTop (𝓝 (-2)))
    (p : Tendsto (fun r : ℝ=>(r:ℂ)*Φ (x r)) atTop (𝓝 β))
    (M : Tendsto (fun r : ℝ=>m r/r) atTop (𝓝 1)) :
    Tendsto (fun r=>actualWeakErnstC E Φ (x r)) atTop (𝓝 β) ∧
    Tendsto (fun r=>(actualWeakErnstP E (x r)).re/r) atTop (𝓝 1) ∧
    Tendsto (fun r=> -(actualWeakErnstP E (x r)).im/m r) atTop (𝓝 0) := by
  let U := actualWeakErnstU E
  let P := actualWeakErnstP E
  let C := actualWeakErnstC E Φ
  have Uv : Tendsto (fun r : ℝ=>(r:ℂ)*U (x r)) atTop (𝓝 1) := by
    have L := e.const_mul (-1/2:ℂ)
    rw [show (-1/2:ℂ)*(-2)=1 by norm_num] at L
    exact L.congr (fun r=>by
      unfold U actualWeakErnstU
      ring)
  have rL : Tendsto (fun r : ℝ=>(r:ℂ)⁻¹) atTop (𝓝 0) := by
    have H := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero (𝕜:=ℝ))
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using H
  have P' := (Uv.inv₀ (one_ne_zero : (1:ℂ)≠0)).sub rL
  simp only [inv_one,sub_zero] at P'
  have Pv : Tendsto (fun r : ℝ=>P (x r)/(r:ℂ)) atTop (𝓝 1) := by
    apply P'.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ),Uv.eventually_ne (one_ne_zero : (1:ℂ)≠0)] with r hr hu
    have R := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hr).ne'
    have Q : U (x r)≠0 := right_ne_zero_of_mul hu
    change ((r:ℂ)*U (x r))⁻¹-(r:ℂ)⁻¹=((U (x r))⁻¹-1)/(r:ℂ)
    field_simp [R,Q]
  have Cv : Tendsto (fun r : ℝ=>C (x r)) atTop (𝓝 β) := by
    have F := p.div Uv one_ne_zero
    simp only [div_one] at F
    apply F.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ),Uv.eventually_ne (one_ne_zero : (1:ℂ)≠0)] with r hr hu
    have R := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hr).ne'
    have Q : U (x r)≠0 := right_ne_zero_of_mul hu
    change (r:ℂ)*Φ (x r)/((r:ℂ)*U (x r))=Φ (x r)/U (x r)
    field_simp [R,Q]
  have reP := Complex.continuous_re.continuousAt.tendsto.comp Pv
  have imP := Complex.continuous_im.continuousAt.tendsto.comp Pv
  simp only [Complex.one_re,Complex.one_im] at reP imP
  have re : Tendsto (fun r=>((P (x r)).re)/r) atTop (𝓝 1) := by
    apply reP.congr
    intro r
    change (P (x r)/(r:ℂ)).re=_
    simp only [div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
  have B : Tendsto (fun r=> -(P (x r)).im/r) atTop (𝓝 0) := by
    have J := imP.neg
    simp only [neg_zero] at J
    apply J.congr
    intro r
    change -(P (x r)/(r:ℂ)).im=_
    simp only [div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_add,neg_mul]
  have Q := B.div M (one_ne_zero : (1:ℝ)≠0)
  simp only [div_one] at Q
  refine ⟨Cv,re,?_⟩
  apply Q.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ),M.eventually_ne (one_ne_zero : (1:ℝ)≠0)] with r hr hm
  have r₀ := (zero_lt_one.trans_le hr).ne'
  have m₀ : m r≠0 := fun E=>hm (by rw [E,zero_div])
  change (-((P (x r)).im)/r)/(m r/r)= -(P (x r)).im/m r
  field_simp [m₀,r₀]

theorem actual_outer_P_b_a_j_first_from_same_complex_chart
    (E Φ : SpaceModel→ℂ) (x : ℝ→SpaceModel) (i : Ix3)
    (diff : ∀ᶠ r in atTop,DifferentiableAt ℝ E (x r) ∧ DifferentiableAt ℝ Φ (x r))
    (U₀ : ∀ᶠ r in atTop,actualWeakErnstU E (x r)≠0)
    (hp : Tendsto (fun r : ℝ=>(fderiv ℝ (actualWeakErnstP E) (x r)) (endUnitAxis i)-
      (((x r) i/r:ℝ):ℂ)) atTop (𝓝 0))
    (hc : Tendsto (fun r : ℝ=>(r:ℂ)*(fderiv ℝ (actualWeakErnstC E Φ) (x r)) (endUnitAxis i))
      atTop (𝓝 0)) :
    let e := endUnitAxis i
    let P := actualWeakErnstP E
    let C := actualWeakErnstC E Φ
    Tendsto (fun r=>graphDir e (fun y=>(P y).re) (x r)-(x r) i/r) atTop (𝓝 0) ∧
    Tendsto (fun r=>graphDir e (fun y=> -(P y).im) (x r)) atTop (𝓝 0) ∧
    Tendsto (fun r=>graphDir e (fun y=>(C y).re) (x r)) atTop (𝓝 0) ∧
    Tendsto (fun r=>graphDir e (fun y=>(C y).im) (x r)) atTop (𝓝 0) := by
  intro e P C
  let U := actualWeakErnstU E
  have invL : Tendsto (fun r : ℝ=>(r:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have c : Tendsto (fun r=>(fderiv ℝ C (x r)) e) atTop (𝓝 0) := by
    have h := invL.mul hc
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    change (r:ℂ)⁻¹*((r:ℂ)*(fderiv ℝ C (x r)) e)=_
    rw [←mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hr).ne'),one_mul]
  have d : ∀ᶠ r in atTop,DifferentiableAt ℝ P (x r) ∧ DifferentiableAt ℝ C (x r) := by
    filter_upwards [diff,U₀] with r h N
    have Ud : DifferentiableAt ℝ U (x r) := by
      have D : DifferentiableAt ℝ (fun y=>(2:ℝ)⁻¹ • ((1:ℂ)-E y)) (x r) :=
        (h.1.const_sub (1:ℂ)).const_smul ((2:ℝ)⁻¹)
      have K : (fun y=>(2:ℝ)⁻¹ • ((1:ℂ)-E y))=U := by
        funext y
        unfold U actualWeakErnstU
        rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,div_eq_mul_inv,mul_comm]
      rwa [K] at D
    exact ⟨(Ud.inv N).sub_const 1,by
      change DifferentiableAt ℝ (fun y=>Φ y/U y) (x r)
      simp only [div_eq_mul_inv]
      exact h.2.mul (Ud.inv N)⟩
  have pre := Complex.continuous_re.continuousAt.tendsto.comp hp
  have pim := (Complex.continuous_im.continuousAt.tendsto.comp hp).neg
  have cre := Complex.continuous_re.continuousAt.tendsto.comp c
  have cim := Complex.continuous_im.continuousAt.tendsto.comp c
  simp only [Complex.zero_re,Complex.zero_im,neg_zero] at pre pim cre cim
  refine ⟨pre.congr' ?_,pim.congr' ?_,cre.congr' ?_,cim.congr' ?_⟩
  · filter_upwards [d] with r Dr
    change ((fderiv ℝ P (x r)) e-(((x r) i/r:ℝ):ℂ)).re=_
    rw [Complex.sub_re,Complex.ofReal_re,(actual_outer_complex_written_direction_projects P (x r) e Dr.1).1]
  · filter_upwards [d] with r Dr
    change -((fderiv ℝ P (x r)) e-(((x r) i/r:ℝ):ℂ)).im=_
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero,(actual_outer_complex_written_direction_projects P (x r) e Dr.1).2]
    unfold graphDir
    change -((fderiv ℝ (fun y=>(P y).im) (x r)) e)=
      (fderiv ℝ (-(fun y=>(P y).im)) (x r)) e
    rw [fderiv_neg,neg_apply]
  · exact d.mono (fun r Dr=>(actual_outer_complex_written_direction_projects C (x r) e Dr.2).1)
  · exact d.mono (fun r Dr=>(actual_outer_complex_written_direction_projects C (x r) e Dr.2).2)

#print axioms actual_outer_same_weak_Ernst_values
#print axioms actual_outer_P_b_a_j_first_from_same_complex_chart
end
end EMClassification.Tod3.SwitchedFlux