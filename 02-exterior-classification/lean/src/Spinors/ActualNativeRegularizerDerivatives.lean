import integration_tod3.SpinActualNativeNormalDiracJets
import integration_tod3.SpinActualSmoothEnergyPairSymmetry

/-! Actual differentiability of the fourth-root regularizer and its
multiplier in the original native chart. These are the same spinor
and same positive regularizer even at a zero of the spinor. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter SpinRegularization
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeRegSpinF (z : SpaceModel→Spin) (τ : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  f (sqSpin (z x)) (τ x)

def actualNativeRegSpinA (z : SpaceModel→Spin) (τ : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  1/(actualNativeRegSpinF z τ x)^2

def actualNativeRegSpinTheta (z : SpaceModel→Spin) (τ : SpaceModel→ℝ) (x : SpaceModel) : Tangent :=
  fun i=>normCutSpatialPartial (fun y=>Real.log (actualNativeRegSpinF z τ y)) x i

theorem actual_native_scalar_hasAxisDeriv (q : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3)
    (hq : DifferentiableAt ℝ q x) :
    HasDerivAt (fun t:ℝ=>q (x+t • endUnitAxis i)) (normCutSpatialPartial q x i) 0 := by
  have L := (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const (endUnitAxis i))
  rw [zero_add,one_smul] at L
  exact hq.hasFDerivAt.comp_hasDerivAt_of_eq 0 L (by simp)

theorem actual_native_spin_norm_partial (z : SpaceModel→Spin) (x : SpaceModel) (i : Ix3)
    (hz : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) :
    normCutSpatialPartial (fun y=>sqSpin (z y)) x i=
      normJet (z x) (fun j=>actualNativeSpinPartial j z x) i := by
  change normCutSpatialPartial (fun y=>hRe (z y) (z y)) x i=_
  rw [actual_native_spin_hRe_partial z z x i hz hz]
  unfold normJet hRe
  ring

theorem actual_native_regularizer_differentiable
    (z : SpaceModel→Spin) (τ : SpaceModel→ℝ) (x : SpaceModel)
    (hz : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x)
    (hτ : DifferentiableAt ℝ τ x) (pos : 0<τ x) :
    DifferentiableAt ℝ (actualNativeRegSpinF z τ) x ∧
      DifferentiableAt ℝ (fun y=>Real.log (actualNativeRegSpinF z τ y)) x ∧
      DifferentiableAt ℝ (actualNativeRegSpinA z τ) x := by
  have U : DifferentiableAt ℝ (fun y=>sqSpin (z y)) x :=
    actual_native_spin_hRe_differentiable z z x hz hz
  have U₀ : 0≤sqSpin (z x) := by
    unfold sqSpin hRe
    nlinarith only [sq_nonneg (z x 0).re,sq_nonneg (z x 0).im,
      sq_nonneg (z x 1).re,sq_nonneg (z x 1).im]
  have p : 0<sqSpin (z x)+(τ x)^2 := by nlinarith only [U₀,sq_pos_of_pos pos]
  have F : DifferentiableAt ℝ (actualNativeRegSpinF z τ) x :=
    (((U.add (hτ.pow 2)).sqrt p.ne').sqrt (Real.sqrt_pos.2 p).ne')
  have fp : 0<actualNativeRegSpinF z τ x := source_f_positive U₀ pos
  have J : DifferentiableAt ℝ (actualNativeRegSpinA z τ) x := by
    unfold actualNativeRegSpinA
    simp only [one_div]
    exact (F.pow 2).inv (pow_ne_zero 2 fp.ne')
  exact ⟨F,F.log fp.ne',J⟩

theorem actual_native_regularizer_axis_chain
    (z : SpaceModel→Spin) (τ : SpaceModel→ℝ) (x : SpaceModel)
    (hz : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x)
    (hτ : DifferentiableAt ℝ τ x) (pos : 0<τ x) (i : Ix3) :
    let F := actualNativeRegSpinF z τ
    let A := actualNativeRegSpinA z τ
    let θ := actualNativeRegSpinTheta z τ x i
    let dτ := normCutSpatialPartial τ x i
    normJet (z x) (fun j=>actualNativeSpinPartial j z x) i=4*(F x)^4*θ-2*τ x*dτ ∧
      normCutSpatialPartial F x i=F x*θ ∧
      normCutSpatialPartial A x i= -2*A x*θ := by
  dsimp only
  let F := actualNativeRegSpinF z τ
  let A := actualNativeRegSpinA z τ
  let θ := actualNativeRegSpinTheta z τ x i
  let U := fun y=>sqSpin (z y)
  let dU := normCutSpatialPartial U x i
  let dτ := normCutSpatialPartial τ x i
  let L := fun t:ℝ=>x+t • endUnitAxis i
  have U₀ : 0≤U x := by
    unfold U sqSpin hRe
    nlinarith only [sq_nonneg (z x 0).re,sq_nonneg (z x 0).im,
      sq_nonneg (z x 1).re,sq_nonneg (z x 1).im]
  have Up : DifferentiableAt ℝ U x := actual_native_spin_hRe_differentiable z z x hz hz
  have L0 : L 0=x := by simp [L]
  have DU : HasDerivAt (fun t=>U (L t)) dU 0 := actual_native_scalar_hasAxisDeriv U x i Up
  have DT : HasDerivAt (fun t=>τ (L t)) dτ 0 := actual_native_scalar_hasAxisDeriv τ x i hτ
  have uL : 0≤U (L 0) := L0 ▸ U₀
  have tL : 0<τ (L 0) := L0 ▸ pos
  have DF := source_regularization_derivative DU DT uL tL
  have DL := source_log_derivative DU DT uL tL
  change HasDerivAt (fun t=>F (L t)) ((dU+2*τ (L 0)*dτ)/(4*(F (L 0))^3)) 0 at DF
  change HasDerivAt (fun t=>Real.log (F (L t)))
    ((dU+2*τ (L 0)*dτ)/(4*(U (L 0)+τ (L 0)^2))) 0 at DL
  rw [L0] at DF DL
  obtain ⟨FF,LL,AA⟩ := actual_native_regularizer_differentiable z τ x hz hτ pos
  have fp : 0<F x := source_f_positive U₀ pos
  have f4 : (F x)^4=U x+(τ x)^2 := source_f_fourth U₀
  have Θ : θ=(dU+2*τ x*dτ)/(4*(F x)^4) := by
    change normCutSpatialPartial (fun y=>Real.log (F y)) x i=_
    rw [←(actual_native_scalar_hasAxisDeriv (fun y=>Real.log (F y)) x i LL).deriv,
      DL.deriv,←f4]
  have gF : normCutSpatialPartial F x i=F x*θ := by
    rw [←(actual_native_scalar_hasAxisDeriv F x i FF).deriv,DF.deriv,Θ]
    field_simp [fp.ne']
  have DA := (hasDerivAt_const (0:ℝ) (1:ℝ)).div (DF.pow 2) (by
    change (F (L 0))^2≠0
    rw [L0]
    exact pow_ne_zero _ fp.ne')
  have aD : normCutSpatialPartial A x i= -2*A x*θ := by
    change HasDerivAt (fun t=>A (L t)) _ 0 at DA
    rw [←(actual_native_scalar_hasAxisDeriv A x i AA).deriv,DA.deriv,Θ]
    simp only [Pi.pow_apply,L0]
    change (0*(F x)^2-1*(2*(F x)^1*((dU+2*τ x*dτ)/(4*(F x)^3))))/((F x)^2)^2=
      -2*(1/(F x)^2)*((dU+2*τ x*dτ)/(4*(F x)^4))
    field_simp [fp.ne']; ring
  have uD : dU=4*(F x)^4*θ-2*τ x*dτ := by
    rw [Θ]
    field_simp [fp.ne']; ring
  refine ⟨?_,gF,aD⟩
  rw [←actual_native_spin_norm_partial z x i hz]
  exact uD

#print axioms actual_native_spin_norm_partial
#print axioms actual_native_regularizer_axis_chain
end
end EMClassification.Tod3.SpinClifford
