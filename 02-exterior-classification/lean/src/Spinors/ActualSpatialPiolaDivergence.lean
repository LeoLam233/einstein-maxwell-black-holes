import integration_tod3.SpinActualSpatialJacobianPiola

/-! Exact coordinate divergence of a Piola-transformed density.
Both derivative terms are evaluated on the actual nonlinear
spatial chart, and no scalar-density covariance is postulated. -/
namespace EMClassification.Tod3.SpinClifford
open scoped ContDiff BigOperators
noncomputable section

def actualSpatialCoordinateDivergence (U : SpaceModel→Tangent) (x : SpaceModel) : ℝ :=
  ∑ i : Ix3,normCutSpatialPartial (fun y=>U y i) x i

def actualSpatialPiolaDensity (F : SpaceModel→SpaceModel) (U : SpaceModel→Tangent)
    (x : SpaceModel) : Tangent := (actualSpatialJacobian F x).adjugate.mulVec (U (F x))

theorem actual_spatial_adjugate_slot_differentiable
    (J : SpaceModel→SpinRealMatrix) (x : SpaceModel)
    (jd : ∀ a b,DifferentiableAt ℝ (fun y=>J y a b) x) (i j : Ix3) :
    DifferentiableAt ℝ (fun y=>(J y).adjugate i j) x := by
  have E := funext (fun y=>actual_spatial_positive_adjugate_cyclic (J y) i j)
  rw [E]
  exact ((jd _ _).mul (jd _ _)).sub ((jd _ _).mul (jd _ _))

theorem actual_spatial_chart_directional_chain
    (F : SpaceModel→SpaceModel) (U : SpaceModel→ℝ) (x : SpaceModel)
    (fd : DifferentiableAt ℝ F x) (ud : DifferentiableAt ℝ U (F x)) (i : Ix3) :
    normCutSpatialPartial (fun y=>U (F y)) x i=
      ∑ k : Ix3,actualSpatialJacobian F x k i*normCutSpatialPartial U (F x) k := by
  change (fderiv ℝ (U ∘ F) x) (endUnitAxis i)=
    ∑ k : Ix3,actualSpatialJacobian F x k i*(fderiv ℝ U (F x)) (endUnitAxis k)
  rw [(ud.hasFDerivAt.comp x fd.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  let L := fderiv ℝ U (F x)
  let v := fderiv ℝ F x (endUnitAxis i)
  change L v=∑ k : Ix3,actualSpatialJacobian F x k i*L (endUnitAxis k)
  have R := congrArg (fun w : SpaceModel=>L w) (sum_smul_endUnitAxis v)
  rw [map_sum] at R
  simp only [map_smul,smul_eq_mul] at R
  simp only [actualSpatialJacobian,actual_spatial_transfer_axis]
  exact R.symm

theorem actual_spatial_Piola_density_divergence
    (F : SpaceModel→SpaceModel) (U : SpaceModel→Tangent) (x : SpaceModel)
    (hf : ContDiffAt ℝ 2 F x) (ud : ∀ j,DifferentiableAt ℝ (fun y=>U y j) (F x)) :
    actualSpatialCoordinateDivergence (actualSpatialPiolaDensity F U) x=
      (actualSpatialJacobian F x).det*actualSpatialCoordinateDivergence U (F x) := by
  let J := actualSpatialJacobian F
  let A := fun y=>(J y).adjugate
  let B := fun y=>U (F y)
  let dA := fun i j=>normCutSpatialPartial (fun y=>A y i j) x i
  let dU := fun j k=>normCutSpatialPartial (fun y=>U y j) (F x) k
  have fd : DifferentiableAt ℝ F x := hf.differentiableAt (by decide)
  have ad (i j : Ix3) : DifferentiableAt ℝ (fun y=>A y i j) x :=
    actual_spatial_adjugate_slot_differentiable J x
      (fun a b=>(actual_spatial_jacobian_slot_jet F x hf a b).differentiableAt) i j
  have bd (j : Ix3) : DifferentiableAt ℝ (fun y=>B y j) x := (ud j).comp x fd
  have d (i : Ix3) : normCutSpatialPartial (fun y=>actualSpatialPiolaDensity F U y i) x i=
      ∑ j : Ix3,(dA i j*B x j+A x i j*(∑ k : Ix3,J x k i*dU j k)) := by
    let G (j : Ix3) (y : SpaceModel) := A y i j*B y j
    have row : (fun y=>actualSpatialPiolaDensity F U y i)=(fun y=>∑ j : Ix3,G j y) := rfl
    have g (j : Ix3) : DifferentiableAt ℝ (G j) x := (ad i j).mul (bd j)
    have D : fderiv ℝ (fun y=>∑ j : Ix3,G j y) x=∑ j : Ix3,fderiv ℝ (G j) x :=
      fderiv_fun_sum (fun j _=>g j)
    rw [row,normCutSpatialPartial,D,_root_.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    have S := actual_native_spin_scalar_axis_mul (fun y=>A y i j) (fun y=>B y j) x i (ad i j) (bd j)
    have C := actual_spatial_chart_directional_chain F (fun y=>U y j) x fd (ud j) i
    change normCutSpatialPartial (G j) x i=dA i j*B x j+A x i j*(∑ k : Ix3,J x k i*dU j k)
    rw [show G j=(fun y=>A y i j*B y j) from rfl,S,C]
  have Z : (∑ i : Ix3,∑ j : Ix3,dA i j*B x j)=0 := by
    rw [Finset.sum_comm]
    simp only [←Finset.sum_mul]
    have p (j : Ix3) : (∑ i : Ix3,dA i j)=0 := actual_spatial_transition_Piola F x hf j
    simp only [p,zero_mul,Finset.sum_const_zero]
  have R : (∑ i : Ix3,∑ j : Ix3,A x i j*(∑ k : Ix3,J x k i*dU j k))=
      ∑ k : Ix3,∑ j : Ix3,(J x*A x) k j*dU j k := by
    have f1 : Fin.succ (0:Fin 2)=(1:Fin 3) := rfl
    have f2 : (Fin.succ (0:Fin 1)).succ=(2:Fin 3) := rfl
    simp only [Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,f1,f2,add_zero]
    ring
  have C : (∑ k : Ix3,∑ j : Ix3,(J x*A x) k j*dU j k)=
      (J x).det*(∑ k : Ix3,dU k k) := by
    have K : J x*A x=(J x).det • (1:SpinRealMatrix) := Matrix.mul_adjugate _
    rw [K,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc,←Finset.mul_sum,Matrix.one_apply,
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  unfold actualSpatialCoordinateDivergence
  simp only [d,Finset.sum_add_distrib]
  rw [Z,zero_add,R,C]

#print axioms actual_spatial_chart_directional_chain
#print axioms actual_spatial_Piola_density_divergence
end
end EMClassification.Tod3.SpinClifford

