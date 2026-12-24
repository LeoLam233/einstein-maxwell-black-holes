import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_WRITTEN_COMPLEX_U_R3

/-! No formal derivative proxy: this is the actual dSlot of the
written potential -U eta - i x dphi, with x=-axisRead 2 in the
positive spacetime orientation. -/
namespace EMClassification.KNConverse
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryPrimitive
open scoped ContDiff
noncomputable section
set_option autoImplicit false
local notation "X" => SpaceTimeModel

def knWrittenAngularX : X→L[ℝ]ℂ :=
  -(Complex.ofRealCLM.comp (axisRead 2))
def knWrittenEta (a:ℝ) (j:KIx) (y:X) : ℂ :=
  knCot 0 j-(a:ℂ)*(1-(knWrittenAngularX y)^2)*knCot 3 j
def knWrittenPotential (a:ℝ) (y:X) (j:KIx) : ℂ :=
  -knWrittenComplexU a y*knWrittenEta a j y-
    Complex.I*knWrittenAngularX y*knCot 3 j

private theorem knActual_dSlot_const (A:ℂ) (x:X) (i:KIx) :
    dSlot (fun _=>A) x i=0 := by simp [dSlot]

private theorem knActual_dSlot_constMul
    (A:ℂ) (f:X→ℂ) (x:X) (i:KIx) (hf:DifferentiableAt ℝ f x) :
    dSlot (fun y=>A*f y) x i=A*dSlot f x i := by
  rw [dSlot_mul i (differentiableAt_const _) hf]
  simp only [knActual_dSlot_const,zero_mul,zero_add]

theorem kn_actual_written_angular_X_read_and_dSlot (x:X) (i:KIx) :
    knWrittenAngularX x=(-(axisRead 2 x):ℝ) ∧
    dSlot knWrittenAngularX x i= -knCot 2 i := by
  constructor
  · change -((axisRead 2 x:ℝ):ℂ)=((-axisRead 2 x:ℝ):ℂ)
    rw [Complex.ofReal_neg]
  · unfold dSlot
    rw [knWrittenAngularX.hasFDerivAt.fderiv]
    change -((axisRead 2 (eAxis i):ℝ):ℂ)= -knCot 2 i
    by_cases h:i=2
    · subst i
      simp [knCot,axisRead,eAxis]
    · simp [knCot,axisRead,eAxis,h,Ne.symm h]

theorem kn_actual_written_eta_dSlot (a:ℝ) (x:X) (i j:KIx) :
    dSlot (knWrittenEta a j) x i=
      -2*(a:ℂ)*knWrittenAngularX x*knCot 2 i*knCot 3 j := by
  let W : X→ℂ := knWrittenAngularX
  have wd : DifferentiableAt ℝ W x := knWrittenAngularX.differentiableAt
  have G := (kn_actual_written_angular_X_read_and_dSlot x i).2
  let k : ℂ := (a:ℂ)*knCot 3 j
  have E : knWrittenEta a j=(fun y=>knCot 0 j-k*(1-W y*W y)) := by
    funext y
    unfold knWrittenEta k W
    ring
  rw [E]
  have H₁ : DifferentiableAt ℝ (fun y=>1-W y*W y) x :=
    (differentiableAt_const _).sub (wd.mul wd)
  have H₂ : dSlot (fun y=>knCot 0 j-k*(1-W y*W y)) x i=
      dSlot (fun _=>knCot 0 j) x i-dSlot (fun y=>k*(1-W y*W y)) x i :=
    dSlot_sub i (differentiableAt_const _) ((differentiableAt_const _).mul H₁)
  have H₃ : dSlot (fun y=>1-W y*W y) x i=
      dSlot (fun _=>1) x i-dSlot (fun y=>W y*W y) x i :=
    dSlot_sub i (differentiableAt_const _) (wd.mul wd)
  rw [H₂,knActual_dSlot_const,knActual_dSlot_constMul k _ x i H₁,H₃,
    knActual_dSlot_const,dSlot_mul i wd wd]
  change _=-2*(a:ℂ)*W x*knCot 2 i*knCot 3 j
  change dSlot W x i= -knCot 2 i at G
  rw [G]
  unfold k
  ring

theorem kn_actual_written_potential_first_jet
    (a:ℝ) (x:X) (r0:0<axisRead 1 x) (i j:KIx) :
    dSlot (fun y=>knWrittenPotential a y j) x i=
      (knWrittenComplexU a x)^2*(knCot 1 i-Complex.I*(a:ℂ)*knCot 2 i)*knWrittenEta a j x+
      (2*(a:ℂ)*knWrittenAngularX x*knWrittenComplexU a x+Complex.I)*knCot 2 i*knCot 3 j := by
  let U := knWrittenComplexU a
  let W : X→ℂ := knWrittenAngularX
  let η := knWrittenEta a j
  have Wd : DifferentiableAt ℝ W x := knWrittenAngularX.differentiableAt
  obtain ⟨Ud,Uj⟩ := kn_actual_written_Complex_U_dSlot a x r0 i
  have ηd : DifferentiableAt ℝ η x := by unfold η knWrittenEta;fun_prop
  have read : (fun y=>knWrittenPotential a y j) =
      fun y=>(-1:ℂ)*(U y*η y)-(Complex.I*knCot 3 j)*W y := by
    funext y
    unfold knWrittenPotential U W η
    ring
  rw [read]
  have J : dSlot (fun y=>(-1:ℂ)*(U y*η y)-(Complex.I*knCot 3 j)*W y) x i=
      dSlot (fun y=>(-1:ℂ)*(U y*η y)) x i-dSlot (fun y=>(Complex.I*knCot 3 j)*W y) x i :=
    dSlot_sub i ((differentiableAt_const _).mul (Ud.mul ηd)) ((differentiableAt_const _).mul Wd)
  have L : dSlot (fun y=>(-1:ℂ)*(U y*η y)) x i=(-1:ℂ)*dSlot (fun y=>U y*η y) x i :=
    knActual_dSlot_constMul (-1) (fun y=>U y*η y) x i (Ud.mul ηd)
  have M : dSlot (fun y=>U y*η y) x i=dSlot U x i*η x+U x*dSlot η x i :=
    dSlot_mul i Ud ηd
  rw [J,L,M,knActual_dSlot_constMul (Complex.I*knCot 3 j) W x i Wd]
  change dSlot U x i=_ at Uj
  have Q : dSlot W x i= -knCot 2 i := (kn_actual_written_angular_X_read_and_dSlot x i).2
  have E : dSlot η x i=_ := kn_actual_written_eta_dSlot a x i j
  rw [Uj,Q,E]
  change _=(U x)^2*(knCot 1 i-Complex.I*(a:ℂ)*knCot 2 i)*η x+
      (2*(a:ℂ)*W x*U x+Complex.I)*knCot 2 i*knCot 3 j
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_written_angular_X_read_and_dSlot
#print axioms EMClassification.KNConverse.kn_actual_written_eta_dSlot
#print axioms EMClassification.KNConverse.kn_actual_written_potential_first_jet
