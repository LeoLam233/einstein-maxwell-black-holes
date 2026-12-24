import TOD2_NORM_ACTUAL_NORMAL_HELICITY_FIELD_COST_R5
import TOD2_NORM_ACTUAL_PLANE_DPHI_EQUALS_HELICITY_ROW_R4
import TOD2_NORM_NATIVE_COLLAR_AXIS_AND_PLANE_EXACT

/-! The φ differentiated in Green and in the helicity
defect is bounded from the same two physical Maxwell
matrices and the first slope of the original selected graph. -/
namespace EMClassification
open Set Filter Function Matrix RadialLiftIVP Tod4
open scoped ContDiff Topology ComplexConjugate
noncomputable section
set_option maxRecDepth 4660
set_option maxHeartbeats 4300000
local notation "E" => SpaceModel
local notation "U" => NormTransverseCylinder
local notation "V" => SpaceTimeModel
local notation "X" => NormPlane

theorem norm_actual_Physical_Maxwell_pair_axis
    (F B:FourMatrix) (i:Ix3) :
    normActualPhysicalMaxwellComplexCovector F B (endUnitAxis i)=complexPhysicalPair F B 0 i.succ := by
  have e : endUnitAxis i=WithLp.toLp 2 (fun j:Ix3=>if j=i then (1:ℝ) else 0) := by
    ext j
    change (if i=j then (1:ℝ) else 0)=(if j=i then 1 else 0)
    simp only [eq_comm]
  rw [e,norm_actual_physical_complex_covector_axis_slots]
  have t (j:Ix3) : (((if j=i then 1 else 0):ℝ):ℂ)=(if j=i then 1 else 0) := by
    by_cases h:j=i <;> simp [h]
  simp_rw [t,ite_mul,one_mul,zero_mul]
  simp

theorem norm_actual_native_planar_Maxwell_derivative_price
    (F B:Cov2) (Z:ℝ) (z0:0<Z) (v:X→ℝ) (x:X) (φ:X→ℂ)
    (vr:ContDiffAt ℝ 2 v x) (K L:ℝ) (_k0:0≤K) (l0:0≤L)
    (a:let J := fun x=>normOriginalNullCollarChartC2 (ContinuousLinearMap.id ℝ E) Z v (0,x)
      ∀u:X,fderiv ℝ φ x u=(chartB F (J x) (eAxis 0) (fderiv ℝ J x u):ℂ)+
        Complex.I*(chartB B (J x) (eAxis 0) (fderiv ℝ J x u):ℂ))
    (cost:let z := normActualNormalizedCollarNativeMark Z v (0,x)
      ∀j:Ix4,|F z 0 j|≤K ∧ |B z 0 j|≤K)
    (slope:∀i:Fin 2,|fderiv ℝ v x (normTruePlanarEndpointAxis i)|≤L) :
    ∀i:Fin 2,‖fderiv ℝ φ x (normTruePlanarEndpointAxis i)‖≤2*(1+L)*K := by
  intro i
  let P := normPhysicalUnscaledTransverseCollar Z v
  let z := normActualNormalizedCollarNativeMark Z v (0,x)
  let u := normTruePlanarEndpointAxis i
  let d := normActualPhysicalMaxwellComplexCovector (F z) (B z)
  have h : fderiv ℝ φ x u=d (fderiv ℝ P (0,x) (0,u)) :=
    norm_actual_real_planar_dPhi_is_same_offplane_field_row F B Z v x φ z0 vr a u
  have chain : fderiv ℝ P (0,x) (0,u)=endUnitAxis i.castSucc+fderiv ℝ v x u • endUnitAxis 2 := by
    rw [norm_actual_physical_w_and_horizontal_axes Z v (0,x) (vr.differentiableAt (by decide)) u 0,add_zero]
    fin_cases i <;> simp [u,normTruePlanarEndpointAxis,normOriginalPlanarPhysicalPoint]
  have q (j:Ix3) : ‖d (endUnitAxis j)‖≤2*K := by
    unfold d
    rw [norm_actual_Physical_Maxwell_pair_axis]
    exact (norm_actual_complex_PhysicalPair_point_price _ _ 0 j.succ).trans
      ((add_le_add (cost j.succ).1 (cost j.succ).2).trans_eq (by ring))
  rw [h,chain,map_add,map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact (add_le_add (q i.castSucc) (mul_le_mul (slope i) (q 2) (norm_nonneg _) l0)).trans_eq
    (by ring)

end
end EMClassification
#print axioms EMClassification.norm_actual_Physical_Maxwell_pair_axis
#print axioms EMClassification.norm_actual_native_planar_Maxwell_derivative_price
