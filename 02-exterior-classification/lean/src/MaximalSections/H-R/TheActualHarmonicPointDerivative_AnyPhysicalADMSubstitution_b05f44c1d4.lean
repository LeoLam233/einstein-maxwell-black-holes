import C30RTod5TheOriginalPhysicalPressureDefectHasItsOwnSmallValueAndExactFirstDecayBeforeNewtonR4
import C30RTod5TheRealRestTimeWrittenSlicePaysItsExactPhysicalFlatSourceWithoutExpandingTheADMTensor

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak Tod3.RestNewton
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4700000

def c30rTod5FlatTailJetAmplitude (K:ℝ):ℝ:=64*K
def c30rTod5FlatTailJetSize (K:ℝ):ℝ:=4*(c30rTod5FlatTailJetAmplitude K)^4
def c30rTod5HarmonicPointPressureSquare
    (γ:SpatialCov2)(Λ σ v:SpaceModel→ℝ)(θ:SpaceModel→Ix3→ℝ):SpaceModel→ℝ:=
  fun y=>actualOuterNativePressureNormSquare (γ y) (Λ y) (σ y) (θ y)
    (fun j=>normCutSpatialPartial v y j)

/-- This is a pointwise calculation on the original abstract slots: no
spacetime data occur in its fields or in the derivative calculation. -/
structure C30RTod5HarmonicFlatPointPrices
    (γ:SpatialCov2)(Λ σ v:SpaceModel→ℝ)(θ:SpaceModel→Ix3→ℝ)(x:SpaceModel)(K:ℝ):Prop where
  pressureDiff : DifferentiableAt ℝ (c30rTod5HarmonicPointPressureSquare γ Λ σ v θ) x
  pressureSmall : c30rTod5HarmonicPointPressureSquare γ Λ σ v θ x≤1/2
  slopeDiff : ∀i,DifferentiableAt ℝ (graphDir (endUnitAxis i) v) x
  raisedGradientDiff : ∀i,DifferentiableAt ℝ (fun y=>actualGraphOuterWeightedGradient γ v y i) x
  raisedPhysicalShiftDiff : ∀i,DifferentiableAt ℝ (fun y=>actualGraphOuterRaisedShift γ θ y i) x
  inverseRead : ∀i j,|((1:Matrix Ix3 Ix3 ℝ) i j)-(γ x)⁻¹ i j|≤
    (c30rTod5FlatTailJetAmplitude K*(1+Real.log ‖x‖)^2)*‖x‖^(-2:ℝ)
  inverseDeriv : ∀i j,|normCutSpatialPartial (fun y=>(γ y)⁻¹ i j) x i|≤
    (c30rTod5FlatTailJetAmplitude K*(1+Real.log ‖x‖)^2)*‖x‖^(-3:ℝ)
  connection : ∀i j,|normCutIntrinsicGamma γ x (endUnitAxis i) (endUnitAxis j) i|≤
    (c30rTod5FlatTailJetAmplitude K*(1+Real.log ‖x‖)^2)*‖x‖^(-3:ℝ)
  hessian : ∀i j,|graphCoreHessian v x i j|≤
    (c30rTod5FlatTailJetAmplitude K*(1+Real.log ‖x‖)^2)*‖x‖^(-(5/2):ℝ)
  slope : ∀j,|graphDir (endUnitAxis j) v x|≤
    (c30rTod5FlatTailJetAmplitude K*(1+Real.log ‖x‖)^2)*‖x‖^(-(3/2):ℝ)
  raisedGradient : ∀j,|actualGraphOuterWeightedGradient γ v x j|≤
    (c30rTod5FlatTailJetAmplitude K*(1+Real.log ‖x‖)^2)*‖x‖^(-(3/2):ℝ)
  raisedPhysicalShift : ∀j,|actualGraphOuterRaisedShift γ θ x j|≤
    (c30rTod5FlatTailJetAmplitude K*(1+Real.log ‖x‖)^2)*‖x‖^(-(3/2):ℝ)
  scalarDeriv : ∀i,|normCutSpatialPartial σ x i|≤K*(1+Real.log ‖x‖)^2/‖x‖^2
  pressureDeriv : ∀i,|normCutSpatialPartial (c30rTod5HarmonicPointPressureSquare γ Λ σ v θ) x i|≤
    36*(c30rTod5FlatTailJetSize K)^4/‖x‖^2

private theorem c30rTod5_nine_power_le_half_from_the_actual_point_threshold
    (r z:ℝ)(rp:0<r)(late:18*z<r):9*z/r≤1/2:=
  (div_le_iff₀ rp).2 (by linarith only [late])

theorem c30rTod5_the_true_abstract_optical_point_budget_produces_every_actual_flat_source_slot_without_ambient_unfolding
    (γ:SpatialCov2)(Λ σ v:SpaceModel→ℝ)(θ:SpaceModel→Ix3→ℝ)(x:SpaceModel)(K Gs Gg:ℝ)
    (K2:2≤K)(Gs0:0≤Gs)(Gg0:0≤Gg)(Ks:Gs≤K)(Kg:Gg≤K)
    (r1:1≤‖x‖):
    let r:=‖x‖
    let W:=1+Real.log r
    let J:=c30rTod5FlatTailJetAmplitude K
    let Y:=c30rTod5FlatTailJetSize K
    W^2≤r→18*Y^4<r→
    ContDiffAt ℝ ∞ v x→
    (∀i,|graphDir (endUnitAxis i) v x|≤K*r^(-(3/2):ℝ))→
    (∀i j,|graphCoreHessian v x i j|≤K*r^(-(5/2):ℝ))→
    0<Λ x→Λ x≤Gs*r→DifferentiableAt ℝ Λ x→
    (1/8:ℝ)≤σ x→σ x≤Gs→DifferentiableAt ℝ σ x→
    (∀i:Ix3,|normCutSpatialPartial Λ x i|≤Gs ∧
      |normCutSpatialPartial σ x i|≤Gs*W^2/r^2 ∧
      DifferentiableAt ℝ (fun y=>θ y i) x ∧ |θ x i|≤Gs*W/r^2 ∧
      ∀j:Ix3,|normCutSpatialPartial (fun y=>θ y i) x j|≤Gs*W/r^3)→
    (∀i j:Ix3,DifferentiableAt ℝ (fun y=>(γ y)⁻¹ i j) x)→
    (∀i j:Ix3,|((γ x)⁻¹) i j|≤2)→
    (∀i j:Ix3,|((1:Matrix Ix3 Ix3 ℝ) i j)-(γ x)⁻¹ i j|≤6*(Gg*(W/r^2)))→
    (∀i j k:Ix3,|normCutSpatialPartial (fun y=>(γ y)⁻¹ i j) x k|≤36*(Gg*(W/r^3)))→
    (∀i j:Ix3,|normCutIntrinsicGamma γ x (endUnitAxis i) (endUnitAxis j) i|≤9*(Gg*(W/r^3)))→
    C30RTod5HarmonicFlatPointPrices γ Λ σ v θ x K:=by
  intro r W J Y Lr big reg ff hh lamPos lamBound lamDiff σp σB σd rows aD iB invg dinvg conn
  have K1:1≤K:=(by norm_num:(1:ℝ)≤2).trans K2
  have K0:0≤K:=zero_le_one.trans K1
  have KJ:K≤J:=by change K≤64*K; linarith
  have J1:1≤J:=K1.trans KJ
  have r0:0<r:=zero_lt_one.trans_le r1
  have W1:1≤W:=by dsimp only [W];linarith only [Real.log_nonneg r1]
  have W0:0≤W:=zero_le_one.trans W1
  have Wr:W≤r^(1/2:ℝ):=by
    rw [←Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le Lr
  have W2:W≤W^2:=by nlinarith only [mul_nonneg W0 (sub_nonneg.mpr W1)]
  have power2: r^(-2:ℝ)=(r^2)⁻¹:=by rw [Real.rpow_neg r0.le,Real.rpow_two]
  have power3: r^(-3:ℝ)=(r^3)⁻¹:=by rw [Real.rpow_neg r0.le,Real.rpow_ofNat]
  have power1: r^(-1:ℝ)=r⁻¹:=by rw [Real.rpow_neg r0.le,Real.rpow_one]
  have W3:W≤r^2:=W2.trans (Lr.trans (by nlinarith only [mul_nonneg r0.le (sub_nonneg.mpr r1)]))
  have K36:36*Gg≤J:=by dsimp only [J,c30rTod5FlatTailJetAmplitude];linarith only [Kg,K0]
  have pad(c:ℝ)(hc:0≤c)(hk:c≤J)(d:ℕ):
      c*(W/r^d)≤(J*W^2)*(r^d)⁻¹:=by
    rw [div_eq_mul_inv,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hk W2 W0 (by dsimp only [J,c30rTod5FlatTailJetAmplitude];positivity))
      (inv_nonneg.mpr (pow_nonneg r0.le _))
  have ds(i:Ix3):DifferentiableAt ℝ (graphDir (endUnitAxis i) v) x:=
    (ContinuousLinearMap.apply ℝ ℝ (endUnitAxis i)).differentiableAt.comp x
      (((reg).fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero)
  have shifted(zz:ℝ)(i:ℕ)(b:ℝ)(hh:|zz|≤Gs*W/r^i)(a:(1/2:ℝ)-(i:ℝ)=b):
      |zz|≤K*r^b:=by
    refine hh.trans ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul Ks Wr W0 K0) (pow_nonneg r0.le _)).trans_eq ?_
    rw [mul_div_assoc,←Real.rpow_natCast,←Real.rpow_sub r0,a]
  have tb(i:Ix3):|θ x i|≤K*r^(-(3/2):ℝ):=shifted _ 2 _ (rows i).2.2.2.1 (by norm_num)
  have tj(i j:Ix3):|normCutSpatialPartial (fun y=>θ y i) x j|≤K*r^(-(5/2):ℝ):=
    shifted _ 3 _ ((rows i).2.2.2.2 j) (by norm_num)
  let V:=fun y i=>normCutSpatialPartial v y i+θ y i
  have Vd(i:Ix3):DifferentiableAt ℝ (fun y=>V y i) x:=(ds i).add (rows i).2.2.1
  have V0(i:Ix3):|V x i|≤J*r^(-(3/2):ℝ):=by
    change |graphDir (endUnitAxis i) v x+θ x i|≤_
    exact (abs_add_le _ _).trans ((add_le_add (ff i) (tb i)).trans (by
      rw [←add_mul];exact mul_le_mul_of_nonneg_right (by dsimp only [J,c30rTod5FlatTailJetAmplitude];linarith only [K0])
        (Real.rpow_nonneg r0.le _)))
  have VJ(i j:Ix3):|normCutSpatialPartial (fun y=>V y i) x j|≤J*r^(-(5/2):ℝ):=by
    have e:normCutSpatialPartial (fun y=>V y i) x j=
        graphCoreHessian v x j i+normCutSpatialPartial (fun y=>θ y i) x j:=by
      let f:=graphDir (endUnitAxis i) v
      let b:=fun y=>θ y i
      have d:fderiv ℝ (fun y=>f y+b y) x=fderiv ℝ f x+fderiv ℝ b x:=by
        exact ((ds i).hasFDerivAt.add ((rows i).2.2.1).hasFDerivAt).fderiv
      exact congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (endUnitAxis j)) d
    rw [e]
    exact (abs_add_le _ _).trans ((add_le_add (hh j i) (tj i j)).trans (by
      rw [←add_mul];exact mul_le_mul_of_nonneg_right (by dsimp only [J,c30rTod5FlatTailJetAmplitude];linarith only [K0])
        (Real.rpow_nonneg r0.le _)))
  have sigJ(i:Ix3):|normCutSpatialPartial σ x i|≤J/r:=by
    refine ((rows i).2.1).trans ?_
    calc
      _≤J*r/r^2:=div_le_div_of_nonneg_right
        (mul_le_mul (Ks.trans KJ) Lr (sq_nonneg _) (zero_le_one.trans J1)) (sq_nonneg r)
      _=_:=by field_simp [r0.ne']
  have ij(i j k:Ix3):|normCutSpatialPartial (fun y=>(γ y)⁻¹ i j) x k|≤J*r^(-1:ℝ):=by
    refine (dinvg i j k).trans ?_
    rw [power1,show 36*(Gg*(W/r^3))=(36*Gg)*W/r^3 by ring]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul K36 W3 W0 (zero_le_one.trans J1)) (pow_nonneg r0.le _)).trans_eq ?_
    field_simp [r0.ne']
  have qdata:=c30rTod5_the_same_original_pressure_defect_reads_its_true_small_value_and_radial_first_derivative_on_each_tail_point
    γ Λ σ V x J J1 r1 lamDiff σd aD Vd
    (by rw [abs_of_pos lamPos];exact lamBound.trans (mul_le_mul_of_nonneg_right (Ks.trans KJ) r0.le))
    (by rw [abs_of_pos ((by norm_num:(0:ℝ)<1/8).trans_le σp)];exact σB.trans (Ks.trans KJ))
    (fun i=>((rows i).1).trans (Ks.trans KJ)) sigJ
    (fun i j=>(iB i j).trans (K2.trans KJ)) ij V0 VJ
  let q:=c30rTod5HarmonicPointPressureSquare γ Λ σ v θ
  have qd:DifferentiableAt ℝ q x:=qdata.1
  have qB:q x≤1/2:=by
    exact ((le_abs_self _).trans qdata.2.1).trans
      (c30rTod5_nine_power_le_half_from_the_actual_point_threshold r (Y^4) r0 big)
  have dAux (t:Ix3→SpaceModel→ℝ) (tD:∀j,DifferentiableAt ℝ (t j) x) (i:Ix3):
      DifferentiableAt ℝ (fun y=>∑j:Ix3,(γ y)⁻¹ i j*t j y) x:=by
    simp only [Fin.sum_univ_three]
    exact (((aD i 0).mul (tD 0)).add ((aD i 1).mul (tD 1))).add ((aD i 2).mul (tD 2))
  have bAux(t:Ix3→SpaceModel→ℝ)(tB:∀j,|t j x|≤K*r^(-(3/2):ℝ))(i:Ix3):
      |∑j:Ix3,(γ x)⁻¹ i j*t j x|≤(J*W^2)*r^(-(3/2):ℝ):=by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑ _j:Ix3,2*(K*r^(-(3/2):ℝ)):=Finset.sum_le_sum (fun j _=>by
        rw [abs_mul];exact mul_le_mul (iB i j) (tB j) (abs_nonneg _) (by norm_num))
      _=6*K*r^(-(3/2):ℝ):=by simp;ring
      _≤_ :=mul_le_mul_of_nonneg_right (by
        have h:6*K≤J:=by dsimp only [J,c30rTod5FlatTailJetAmplitude];linarith only [K0]
        exact h.trans (le_mul_of_one_le_right (zero_le_one.trans J1) (one_le_pow₀ W1)))
        (Real.rpow_nonneg r0.le _)
  have tH:K≤J*W^2:=KJ.trans (le_mul_of_one_le_right (zero_le_one.trans J1) (one_le_pow₀ W1))
  have g₀(i j:Ix3):|((1:Matrix Ix3 Ix3 ℝ) i j)-(γ x)⁻¹ i j|≤(J*W^2)*r^(-2:ℝ):=
    (invg i j).trans (by
      rw [power2,show 6*(Gg*(W/r^2))=(6*Gg)*(W/r^2) by ring]
      exact pad _ (by positivity) (by dsimp only [J,c30rTod5FlatTailJetAmplitude];linarith only [Kg,K0]) 2)
  have g₁(i j:Ix3):|normCutSpatialPartial (fun y=>(γ y)⁻¹ i j) x i|≤(J*W^2)*r^(-3:ℝ):=
    (dinvg i j i).trans (by
      rw [power3,show 36*(Gg*(W/r^3))=(36*Gg)*(W/r^3) by ring]
      exact pad _ (by positivity) K36 3)
  have gΓ(i j:Ix3):|normCutIntrinsicGamma γ x (endUnitAxis i) (endUnitAxis j) i|≤(J*W^2)*r^(-3:ℝ):=
    (conn i j).trans (by
      rw [power3,show 9*(Gg*(W/r^3))=(9*Gg)*(W/r^3) by ring]
      exact pad _ (by positivity) (by dsimp only [J,c30rTod5FlatTailJetAmplitude];linarith only [Kg,K0]) 3)
  exact ⟨qd,qB,ds,dAux (fun j=>graphDir (endUnitAxis j) v) ds,
    dAux (fun i y=>θ y i) (fun i=>(rows i).2.2.1),g₀,g₁,gΓ,
    (fun i j=>(hh i j).trans (mul_le_mul_of_nonneg_right tH (Real.rpow_nonneg r0.le _))),
    (fun i=>(ff i).trans (mul_le_mul_of_nonneg_right tH (Real.rpow_nonneg r0.le _))),
    bAux (fun j=>graphDir (endUnitAxis j) v) ff,bAux (fun i y=>θ y i) tb,
    (fun i=>((rows i).2.1).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right Ks (sq_nonneg W)) (sq_nonneg r))),qdata.2.2⟩
#print axioms c30rTod5_the_true_abstract_optical_point_budget_produces_every_actual_flat_source_slot_without_ambient_unfolding
end
end EMClassification.Tod4
