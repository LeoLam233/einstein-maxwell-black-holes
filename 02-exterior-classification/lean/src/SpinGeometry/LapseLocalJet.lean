import C30RSeatSpin.PhysicalLapseSquare

/-! The normalized lapse uses the differentiable germ of the original
identity, not an externally prescribed jet variable. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Tod4 SpinClifford RestHarmonic PairedGeometry SwitchedFlux RestNewton
open scoped Topology ContDiff
noncomputable section

theorem differentiate_original_lapse_norm (Q P b a j:SpaceModel→ℝ) (x e:SpaceModel)
    (qD:DifferentiableAt ℝ Q x) (pD:DifferentiableAt ℝ P x) (bD:DifferentiableAt ℝ b x)
    (aD:DifferentiableAt ℝ a x) (jD:DifferentiableAt ℝ j x)
    (row:(fun y=>Q y^2)=ᶠ[𝓝 x] fun y=>P y^2+b y^2+a y^2+j y^2-1) :
    Q x * graphDir e Q x=P x * graphDir e P x+b x * graphDir e b x+
      a x * graphDir e a x+j x * graphDir e j x := by
  have L:=(qD.hasFDerivAt.pow 2).fderiv
  have S:=(((((pD.hasFDerivAt.pow 2).add (bD.hasFDerivAt.pow 2)).add (aD.hasFDerivAt.pow 2)).add
    (jD.hasFDerivAt.pow 2)).sub_const (1:ℝ)).fderiv
  have LH: (fderiv ℝ (fun y=>Q y^2) x) e= (fderiv ℝ (fun y=>P y^2+b y^2+a y^2+j y^2-1) x) e :=
    congrArg (fun z:SpaceModel→L[ℝ]ℝ=>z e) row.fderiv_eq
  change fderiv ℝ (fun y=>Q y^2) x=_ at L
  change fderiv ℝ (fun y=>P y^2+b y^2+a y^2+j y^2-1) x=_ at S
  rw [L,S] at LH
  simp only [Nat.cast_ofNat,pow_one,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.add_apply] at LH
  unfold graphDir
  linear_combination LH/2

theorem reciprocal_slots_are_differentiable_on_the_same_physical_germ (E Φ:SpaceModel→ℂ)
    (x:SpaceModel) (Ed:DifferentiableAt ℝ E x) (Φd:DifferentiableAt ℝ Φ x)
    (good:actualWeakErnstU E x≠0) :
    DifferentiableAt ℝ (fun y=>(actualWeakErnstP E y).re) x ∧
    DifferentiableAt ℝ (fun y=> -(actualWeakErnstP E y).im) x ∧
    DifferentiableAt ℝ (fun y=>(actualWeakErnstC E Φ y).re) x ∧
    DifferentiableAt ℝ (fun y=>(actualWeakErnstC E Φ y).im) x := by
  have ud:DifferentiableAt ℝ (actualWeakErnstU E) x := by
    have eq:actualWeakErnstU E=(fun y=>(2:ℝ)⁻¹ • ((1:ℂ)-E y)):=by
      funext y
      unfold actualWeakErnstU
      rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,div_eq_mul_inv,mul_comm]
    rw [eq]
    exact (Ed.const_sub (1:ℂ)).const_smul ((2:ℝ)⁻¹)
  have pd:DifferentiableAt ℝ (actualWeakErnstP E) x := (ud.inv good).sub_const 1
  have cd:DifferentiableAt ℝ (actualWeakErnstC E Φ) x := by
    change DifferentiableAt ℝ (fun y=>Φ y/actualWeakErnstU E y) x
    simp only [div_eq_mul_inv]
    exact Φd.mul (ud.inv good)
  exact ⟨Complex.reCLM.differentiableAt.comp x pd,(Complex.imCLM.differentiableAt.comp x pd).neg,
    Complex.reCLM.differentiableAt.comp x cd,Complex.imCLM.differentiableAt.comp x cd⟩

#print axioms differentiate_original_lapse_norm
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin