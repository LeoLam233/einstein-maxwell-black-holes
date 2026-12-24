import integration_tod3.RestActualMaxwellSpatialPDE
import TOD4_LORENTZ_HODGE_SQUARE_R6

/-! The same signed physical dual of the original F is the real
magnetic form in the Ernst pair. Its co-closed equation follows
from the original dF=0 and the already verified Lorentz star².
No orientation is re-selected for the magnetic source. -/
namespace EMClassification.Tod3.RestHarmonic
open Filter Set Tod4 StationaryRicci
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

def restWrittenSignedDual (s : ℝ) (g F : Cov2) : Cov2 :=
  fun x=>s • hodgeTwo g F x

theorem rest_written_raise_two_constant_scale
    (g F : Cov2) (x : SpaceTimeModel) (s : ℝ) :
    raiseTwo g (fun y=>s • F y) x=s • raiseTwo g F x := by
  rw [raiseTwo_matrix_product,raiseTwo_matrix_product]
  rw [Matrix.mul_smul,Matrix.smul_mul]

theorem rest_written_Hodge_constant_scale
    (g F : Cov2) (x : SpaceTimeModel) (s : ℝ) :
    hodgeTwo g (fun y=>s • F y) x=s • hodgeTwo g F x := by
  ext i j
  unfold hodgeTwo
  rw [rest_written_raise_two_constant_scale]
  simp only [Matrix.smul_apply,smul_eq_mul]
  have E : (∑ a : Ix4,∑ b : Ix4,leviCivita i j a b*(s*raiseTwo g F x a b))=
      s*(∑ a : Ix4,∑ b : Ix4,leviCivita i j a b*raiseTwo g F x a b) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>by ring))
  change _=s*((Real.sqrt (-(g x).det)/2)*(∑ a : Ix4,∑ b : Ix4,leviCivita i j a b*raiseTwo g F x a b))
  rw [E]
  ring

theorem rest_written_Hodge_point_congr (g B F : Cov2) (x : SpaceTimeModel)
    (E : B x=F x) : hodgeTwo g B x=hodgeTwo g F x := by
  unfold hodgeTwo raiseTwo
  rw [E]

theorem rest_written_actual_Hodge_square
    (g F : Cov2) (x : SpaceTimeModel)
    (J : FourMatrix) (hj : IsUnit J.det) (hm : g x=J.transpose*ηLorentzFour*J)
    (hF : ∀ a b,F x a b= -F x b a) :
    hodgeTwo g (hodgeTwo g F) x= -F x := by
  have E (B : Cov2) : physicalPointDual (g x) (B x) 1=hodgeTwo g B x := by
    ext a b
    rw [physicalPointDual_eq_coord]
    ring
  have H := physicalPointDual_square_in_real_frame (g x) (F x) J 1 (Or.inl rfl) hj hm hF
  rwa [E F,E (hodgeTwo g F)] at H

theorem rest_actual_signed_magnetic_Maxwell_from_original_dF
    (g F B : Cov2) (x : SpaceTimeModel) (s : ℝ)
    (hLor : ∀ᶠ y in 𝓝 x,∃ J : FourMatrix,IsUnit J.det ∧ g y=J.transpose*ηLorentzFour*J)
    (hF : MetricJetAt F x)
    (hSk : ∀ᶠ y in 𝓝 x,∀ i j,F y i j= -F y j i)
    (hRead : B=ᶠ[𝓝 x] restWrittenSignedDual s g F)
    (hMax : ∀ i j k,exteriorDerivative F x i j k=0) :
    ∀ i j k,exteriorDerivative (hodgeTwo g B) x i j k=0 := by
  have E : hodgeTwo g B=ᶠ[𝓝 x] (fun y=> (-s) • F y) := by
    filter_upwards [hLor,hSk,hRead] with y hy hFy hB
    obtain ⟨J,hJ,hm⟩ := hy
    rw [rest_written_Hodge_point_congr g B _ y hB]
    change hodgeTwo g (fun z=>s • hodgeTwo g F z) y=(-s) • F y
    rw [rest_written_Hodge_constant_scale,rest_written_actual_Hodge_square g F y J hJ hm hFy,
      smul_neg,neg_smul]
  have H (a i j : Ix4) :
      chartPartial (fun y=>hodgeTwo g B y i j) x a= -s*chartPartial (fun y=>F y i j) x a := by
    have Q : (fun y=>hodgeTwo g B y i j)=ᶠ[𝓝 x] (fun y=> (-s)*F y i j) :=
      E.mono (fun y h=>congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M i j) h)
    have R : chartPartial (fun y=>hodgeTwo g B y i j) x a=
        chartPartial (fun y=> (-s)*F y i j) x a := by unfold chartPartial; rw [Q.fderiv_eq]
    exact R.trans (actual_partial_const_mul (-s) (fun y=>F y i j) x a (hF i j))
  intro i j k
  unfold exteriorDerivative
  rw [H,H,H,←mul_add,←mul_add]
  exact mul_eq_zero.mpr (Or.inr (hMax i j k))

#print axioms rest_written_Hodge_constant_scale
#print axioms rest_written_actual_Hodge_square
#print axioms rest_actual_signed_magnetic_Maxwell_from_original_dF
end
end EMClassification.Tod3.RestHarmonic
