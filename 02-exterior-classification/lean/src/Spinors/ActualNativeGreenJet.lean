import integration_tod3.SpinActualDiracGreenCurrentAlgebra
import integration_tod3.SpinActualNativeMetricCompatibility

/-! Actual differentiation of the complex spinor current in the same
native spatial chart. No abstract regularity or chosen independent
first jets appear in the output. -/
namespace EMClassification.Tod3.SpinClifford
open scoped BigOperators
noncomputable section

def actualNativeSpinPartial (i : Ix3) (q : SpaceModel→Spin) (x : SpaceModel) : Spin :=
  fun a=>fderiv ℝ (fun y=>q y a) x (endUnitAxis i)

def actualNativeTangentPartial (i : Ix3) (q : SpaceModel→Tangent) (x : SpaceModel) : Tangent :=
  fun a=>normCutSpatialPartial (fun y=>q y a) x i

theorem actual_native_spin_hRe_partial
    (z w : SpaceModel→Spin) (x : SpaceModel) (i : Ix3)
    (hz : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x)
    (hw : ∀ a,DifferentiableAt ℝ (fun y=>w y a) x) :
    normCutSpatialPartial (fun y=>hRe (z y) (w y)) x i=
      hRe (actualNativeSpinPartial i z x) (w x)+hRe (z x) (actualNativeSpinPartial i w x) := by
  have Zr (a : Fin 2) := Complex.reCLM.hasFDerivAt.comp x (hz a).hasFDerivAt
  have Zi (a : Fin 2) := Complex.imCLM.hasFDerivAt.comp x (hz a).hasFDerivAt
  have Wr (a : Fin 2) := Complex.reCLM.hasFDerivAt.comp x (hw a).hasFDerivAt
  have Wi (a : Fin 2) := Complex.imCLM.hasFDerivAt.comp x (hw a).hasFDerivAt
  have D := ((Zr 0).mul (Wr 0)).add ((Zi 0).mul (Wi 0)) |>.add
     (((Zr 1).mul (Wr 1)).add ((Zi 1).mul (Wi 1)))
  change HasFDerivAt (fun y=>hRe (z y) (w y)) _ x at D
  rw [normCutSpatialPartial,D.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    Function.comp_apply,Complex.reCLM_apply,Complex.imCLM_apply,actualNativeSpinPartial,hRe]
  ring

theorem actual_native_spin_hRe_differentiable
    (z w : SpaceModel→Spin) (x : SpaceModel)
    (hz : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x)
    (hw : ∀ a,DifferentiableAt ℝ (fun y=>w y a) x) :
    DifferentiableAt ℝ (fun y=>hRe (z y) (w y)) x := by
  have R (a : Fin 2) := Complex.reCLM.differentiableAt.comp x (hz a)
  have I (a : Fin 2) := Complex.imCLM.differentiableAt.comp x (hz a)
  have S (a : Fin 2) := Complex.reCLM.differentiableAt.comp x (hw a)
  have J (a : Fin 2) := Complex.imCLM.differentiableAt.comp x (hw a)
  exact (((R 0).mul (S 0)).add ((I 0).mul (J 0))).add (((R 1).mul (S 1)).add ((I 1).mul (J 1)))

theorem actual_native_spin_cl_basis_deriv (z : SpaceModel→Spin) (x : SpaceModel)
    (hz : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) (i : Ix3) (k : Fin 3) (a : Fin 2) :
    DifferentiableAt ℝ (fun y=>cl k (z y) a) x ∧
      actualNativeSpinPartial i (fun y=>cl k (z y)) x a=
        cl k (actualNativeSpinPartial i z x) a := by
  have L (a : Fin 2) : DifferentiableAt ℝ (fun y=>Complex.I*z y a) x ∧
      fderiv ℝ (fun y=>Complex.I*z y a) x (endUnitAxis i)=
        Complex.I*(fderiv ℝ (fun y=>z y a) x (endUnitAxis i)) := by
    have D := (hasFDerivAt_const (𝕜:=ℝ) Complex.I x).mul (hz a).hasFDerivAt
    refine ⟨D.differentiableAt,?_⟩
    change HasFDerivAt (fun y=>Complex.I*z y a) _ x at D
    rw [D.fderiv]
    simp
  fin_cases k <;> fin_cases a
  · exact L 1
  · exact L 0
  · exact ⟨hz 1,rfl⟩
  · have D := (hz 0).hasFDerivAt.neg
    change HasFDerivAt (fun y=> -(z y 0)) _ x at D
    refine ⟨D.differentiableAt,?_⟩
    change fderiv ℝ (fun y=> -(z y 0)) x (endUnitAxis i)=
      -(fderiv ℝ (fun y=>z y 0) x (endUnitAxis i))
    rw [D.fderiv]
    rfl
  · exact L 0
  · have D := (hasFDerivAt_const (𝕜:=ℝ) (-Complex.I) x).mul (hz 1).hasFDerivAt
    change HasFDerivAt (fun y=> -Complex.I*z y 1) _ x at D
    refine ⟨D.differentiableAt,?_⟩
    change fderiv ℝ (fun y=> -Complex.I*z y 1) x (endUnitAxis i)=
      -Complex.I*(fderiv ℝ (fun y=>z y 1) x (endUnitAxis i))
    rw [D.fderiv]
    simp

theorem actual_native_spin_clifford_deriv (V : SpaceModel→Tangent) (z : SpaceModel→Spin)
    (x : SpaceModel) (i : Ix3)
    (hv : ∀ k,DifferentiableAt ℝ (fun y=>V y k) x)
    (hz : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) :
    (∀ a,DifferentiableAt ℝ (fun y=>clV (V y) (z y) a) x) ∧
      actualNativeSpinPartial i (fun y=>clV (V y) (z y)) x=
        clV (actualNativeTangentPartial i V x) (z x)+clV (V x) (actualNativeSpinPartial i z x) := by
  have H (k : Fin 3) (a : Fin 2) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x (hv k).hasFDerivAt).mul
      (actual_native_spin_cl_basis_deriv z x hz i k a).1.hasFDerivAt
  have L (a : Fin 2) :
      fderiv ℝ (fun y=>clV (V y) (z y) a) x=
        _ := (((H 0 a).add (H 1 a)).add (H 2 a)).fderiv
  refine ⟨fun a=>(((H 0 a).add (H 1 a)).add (H 2 a)).differentiableAt,?_⟩
  funext a
  unfold actualNativeSpinPartial at *
  rw [L]
  simp only [clV,add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply,Function.comp_apply,Pi.add_apply,Pi.smul_apply,actualNativeTangentPartial,normCutSpatialPartial]
  have R (k : Fin 3) := (actual_native_spin_cl_basis_deriv z x hz i k a).2
  unfold actualNativeSpinPartial at R
  rw [R 0,R 1,R 2]
  ring

#print axioms actual_native_spin_hRe_partial
#print axioms actual_native_spin_cl_basis_deriv
#print axioms actual_native_spin_clifford_deriv
end
end EMClassification.Tod3.SpinClifford
