import integration_tod3.StationaryActualCoordinateConnection
import GEODESIC_ACTUAL_CHART_CONNECTION
import Mathlib.Tactic.NoncommRing

/-! True nonlinear written chart transformation for a physically
affinely parametrized geodesic. First identify the actual Jacobian
and ordinary second derivative on all tangent slots. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function ChartCovariance Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem rest_mass_actual_written_jacobian_mulvec_is_fderiv
    (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel) (hf : DifferentiableAt ℝ f x)
    (v : SpaceTimeModel) :
    actualChartJacobian f x *ᵥ (fun i=>v i)=(fun i=>fderiv ℝ f x v i) := by
  funext i
  let L := (axisRead i).comp (fderiv ℝ f x)
  have E := congrArg L (sum_smul_eAxis v)
  simp only [map_sum,map_smul,smul_eq_mul] at E
  change (∑ j : Ix4,v j*(fderiv ℝ f x (eAxis j)) i)=(fderiv ℝ f x v) i at E
  rw [←E]
  simp only [Matrix.mulVec,dotProduct,actual_axis_jacobian f x hf]
  exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)

theorem rest_mass_actual_written_connection_mulvec_is_true_gamma
    (g : Cov2) (x u v : SpaceTimeModel) :
    (∑ i : Ix4,u i • connectionSlots g x i) *ᵥ (fun j=>v j)=
      (fun a=>chartGamma g x u v a) := by
  funext a
  change _=chartGamma g x u v a
  rw [chartGamma_coord]
  simp only [Matrix.mulVec,dotProduct,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    connectionSlots,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _=>Finset.sum_congr rfl (fun _ _=>by ring))

theorem rest_mass_actual_derivative_of_Jacobian_is_true_second_jet
    (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel) (hf : ContDiffAt ℝ 2 f x)
    (i a j : Ix4) :
    matrixChartPartial (actualChartJacobian f) x i a j=
      ((fderiv ℝ (fderiv ℝ f) x (eAxis i)) (eAxis j)) a := by
  let L := (axisRead a).comp (ContinuousLinearMap.apply ℝ SpaceTimeModel (eAxis j))
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
  have D := L.hasFDerivAt.comp x hf1.hasFDerivAt
  have Eq : (fun y=>actualChartJacobian f y a j)=ᶠ[𝓝 x]
      (fun y=>L (fderiv ℝ f y)) :=
    (hf.eventually (by decide)).mono (fun y hy=>actual_axis_jacobian f y
      (hy.differentiableAt (by decide)) a j)
  change (fderiv ℝ (fun y=>actualChartJacobian f y a j) x) (eAxis i)=_
  change HasFDerivAt (fun y=>L (fderiv ℝ f y)) _ x at D
  rw [Eq.fderiv_eq,D.fderiv]
  rfl

theorem rest_mass_actual_written_second_slot_mulvec
    (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel) (hf : ContDiffAt ℝ 2 f x)
    (u v : SpaceTimeModel) :
    (∑ i : Ix4,u i • matrixChartPartial (actualChartJacobian f) x i) *ᵥ (fun j=>v j)=
      (fun a=>((fderiv ℝ (fderiv ℝ f) x u) v) a) := by
  let D := fderiv ℝ (fderiv ℝ f) x
  funext a
  change _=(D u v) a
  conv_rhs => rw [←sum_smul_eAxis u]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply]
  change _=axisRead a (∑ i : Ix4,u i • D (eAxis i) v)
  simp only [map_sum,map_smul,smul_eq_mul]
  simp only [Matrix.mulVec,dotProduct,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [←sum_smul_eAxis v]
  simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _=>by
    rw [rest_mass_actual_derivative_of_Jacobian_is_true_second_jet f x hf]
    have E : axisRead a (D (eAxis i) (eAxis j))=((fderiv ℝ (fderiv ℝ f) x (eAxis i)) (eAxis j)) a := rfl
    rw [E]
    ring)

theorem rest_mass_actual_coordinate_full_Christoffel_motion
    (g : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (hf : ContDiffAt ℝ 2 f x) (hJ : IsUnit (actualChartJacobian f x).det)
    (hG : MetricConnectionAt g (f x)) (hG0 : IsUnit (g (f x)).det)
    (hGd : MetricJetAt g (f x)) (u v : SpaceTimeModel) :
    fderiv ℝ f x (chartGamma (actualCoordinatePull f g) x u v)=
      chartGamma g (f x) (fderiv ℝ f x u) (fderiv ℝ f x v)+
      fderiv ℝ (fderiv ℝ f) x u v := by
  let J := actualChartJacobian f x
  let U := matrixChartPartial (actualChartJacobian f) x
  let C := oldConnectionInNewDirections f g x
  let B := fun i=>connectionSlots g (f x) i
  let D := fderiv ℝ f x
  let ζ := fun a : Ix4=>v a
  let Γ := ∑ i : Ix4,u i • connectionSlots (actualCoordinatePull f g) x i
  have d : DifferentiableAt ℝ f x := hf.differentiableAt (by decide)
  have hrs : J*J⁻¹=1 := Matrix.mul_nonsing_inv _ hJ
  have H (i : Ix4) : J*connectionSlots (actualCoordinatePull f g) x i=C i*J+U i := by
    rw [actual_coordinate_Christoffel_gauge g f x hf hJ hG hG0 hGd i]
    unfold gaugeΓ
    change J*(J⁻¹*C i*J+J⁻¹*U i)=_
    rw [mul_add]
    calc
      _=(J*J⁻¹)*C i*J+(J*J⁻¹)*U i := by noncomm_ring
      _=_ := by rw [hrs,one_mul,one_mul]
  have G : J*Γ=(∑ i : Ix4,u i • C i)*J+(∑ i : Ix4,u i • U i) := by
    unfold Γ
    simp only [Matrix.mul_sum,mul_smul_comm,H,smul_add,Finset.sum_add_distrib,
      Matrix.sum_mul,smul_mul_assoc]
  have MC : (∑ i : Ix4,u i • C i)=(∑ j : Ix4,(D u j) • B j) := by
    have K := rest_mass_actual_written_jacobian_mulvec_is_fderiv f x d u
    ext r s
    change (∑ i : Ix4,u i • (∑ j : Ix4,J j i • B j)) r s=(∑ j : Ix4,D u j • B j) r s
    have V (j : Ix4) : D u j=∑ i : Ix4,J j i*u i := (congrFun K j).symm
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    simp_rw [V,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _=>Finset.sum_congr rfl (fun _ _=>by ring))
  apply PiLp.ext
  intro a
  have vJ : J*ᵥζ=(fun i=>D v i) := rest_mass_actual_written_jacobian_mulvec_is_fderiv f x d v
  have GG := rest_mass_actual_written_connection_mulvec_is_true_gamma
    (actualCoordinatePull f g) x u v
  have dv := rest_mass_actual_written_jacobian_mulvec_is_fderiv f x d
    (chartGamma (actualCoordinatePull f g) x u v)
  change J*ᵥ(fun i=>chartGamma (actualCoordinatePull f g) x u v i)=_ at dv
  have E : (fun i=>D (chartGamma (actualCoordinatePull f g) x u v) i)=
      (fun i=>chartGamma g (f x) (D u) (D v) i)+
        (fun i=>fderiv ℝ (fderiv ℝ f) x u v i) := by
    rw [←dv,←GG]
    change J*ᵥ(Γ*ᵥζ)=_
    rw [Matrix.mulVec_mulVec,G,MC,Matrix.add_mulVec,←Matrix.mulVec_mulVec,vJ]
    rw [rest_mass_actual_written_connection_mulvec_is_true_gamma g (f x) (D u) (D v),
      rest_mass_actual_written_second_slot_mulvec f x hf]
  exact congrFun E a

#print axioms rest_mass_actual_written_jacobian_mulvec_is_fderiv
#print axioms rest_mass_actual_written_connection_mulvec_is_true_gamma
#print axioms rest_mass_actual_derivative_of_Jacobian_is_true_second_jet
#print axioms rest_mass_actual_written_second_slot_mulvec
#print axioms rest_mass_actual_coordinate_full_Christoffel_motion
end
end EMClassification.Tod3.RestHarmonic
