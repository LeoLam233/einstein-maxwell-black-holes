import integration_tod3.RestActualFarMaxwellRecovery
import integration_tod3.RestActualMaxwellSpatialPDE

/-! The genuine nonlinear source in the C30R rest-frame
bootstrap. Maxwell is paid by the same two original potentials,
rather than by an independent improved Faraday decay premise. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Tod4
open scoped BigOperators Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_actual_three_field_metric_doubled_source
    (g F : Cov2) (u v : SpaceTimeModel→ℝ) (W : SpaceModel→ℝ)
    (x : SpaceModel) (z : SpaceTimeModel) (i j : Ix4) (s K ε D b Ug Ud Uv Ue Um : ℝ)
    (r0 : 0<‖x‖) (hs : s=1 ∨ s= -1) (hd : (g z).det<0)
    (K0 : 0≤K) (ε0 : 0≤ε) (D0 : 0≤D) (Ue0 : 0≤Ue) (Um0 : 0≤Um)
    (hD : (Real.sqrt (-(g z).det))⁻¹≤D)
    (hg : ∀ a b,ContDiffAt ℝ ∞ (fun y=>g y a b) z)
    (hQ : ∀ a b,|restWrittenMetricInv g z a b|≤K)
    (hG : ∀ a b,|g z a b|≤K)
    (hε : ∀ a b,|restWrittenMetricInv g z a b-originalRestFlatMetric a b|≤ε)
    (hsmall : 32*ε*(K+1)≤1)
    (hU : ∀ a b₁,|g z a b₁-originalRestFlatMetric a b₁|≤Ug*‖x‖^(-b))
    (hGd : ∀ a b₁ c,|restWrittenMetricFirst g z a b₁ c|≤Ud*‖x‖^(-1-b))
    (hGv : ∀ a b₁ : Ix3,|restWrittenMetricSecond g z a.succ b₁.succ i j|≤Uv*‖x‖^(-2-b))
    (hSk : ∀ i j,F z i j= -F z j i)
    (e : ∀ k : Ix3,chartPartial u z k.succ=F z 0 k.succ)
    (m : ∀ k : Ix3,chartPartial v z k.succ=s*hodgeTwo g F z 0 k.succ)
    (hE : ∀ k : Ix3,|chartPartial u z k.succ|≤Ue*‖x‖^(-1-b))
    (hM : ∀ k : Ix3,|chartPartial v z k.succ|≤Um*‖x‖^(-1-b))
    (eq : graphCoreLaplacian W x=
      2*restWrittenNonprincipalRicci g z i j-restWrittenHarmonicProduct g z i j-
        restWrittenHarmonicProduct g z j i-4*emStress g F z i j+restWrittenEuclideanDefect g z i j) :
    let Uf := 32*(Ue+D*Um)
    |graphCoreLaplacian W x|≤(4608*K^2*Ud^2+(64*K+256*K^3)*Uf^2+144*K*Ug*Uv)*‖x‖^(-2-2*b) := by
  let Uf := 32*(Ue+D*Um)
  have P : ∀ a b₁,|F z a b₁|≤Uf*‖x‖^(-1-b) := by
    intro a b₁
    refine (rest_actual_far_Maxwell_from_same_two_physical_potentials g F z u v
      s K ε D _ _ hs hd K0 ε0 D0 (by positivity) (by positivity) hD hQ hε hsmall hSk e m hE hM a b₁).trans_eq ?_
    unfold Uf
    ring
  exact rest_same_metric_Euclidean_doubled_source_power g F W x z i j
    K b Ug Ud Uv Uf r0 hg (isUnit_iff_ne_zero.mpr hd.ne) hQ hG hU hGd hGv P eq

theorem rest_actual_potential_principal_source_price
    (g B : Cov2) (z : SpaceTimeModel) (K d e : ℝ)
    (hQ : ∀ a b,|restWrittenMetricInv g z a b|≤K)
    (hD : ∀ a b c,|restWrittenMetricFirst g z a b c|≤d)
    (hB : ∀ a b,|B z a b|≤e) :
    |restWrittenPotentialSource g B z|≤384*K^2*d*e := by
  unfold restWrittenPotentialSource
  have H (a b k : Ix4) : |restWrittenMetricInv g z a b*christoffel g z k a 0*B z k b|≤
      K*(6*K*d)*e :=
    rest_abs_mul_three _ _ _ _ _ _ (hQ a b)
      (rest_actual_raised_Gamma_price g z K d hQ hD k a 0) (hB k b)
  exact (rest_abs_sum_four_twice _ _ (fun a b=>
    rest_abs_sum_four _ _ (H a b))).trans_eq (by ring)

theorem rest_actual_potential_Euclidean_defect_price
    (g : Cov2) (φ : SpaceTimeModel→ℝ) (z : SpaceTimeModel) (K u v : ℝ)
    (hd : IsUnit (g z).det)
    (hQ : ∀ a b,|restWrittenMetricInv g z a b|≤K)
    (hG : ∀ a b,|g z a b-originalRestFlatMetric a b|≤u)
    (hE : ∀ a b : Ix3,|restWrittenScalarSecond φ z a.succ b.succ|≤v) :
    |restScalarEuclideanDefect g φ z|≤144*K*u*v := by
  have H (a k : Ix3) : |(if a=k then 1 else 0)-restWrittenMetricInv g z a.succ k.succ|≤16*K*u := by
    rw [←rest_original_flat_spatial_slot a k,abs_sub_comm]
    exact rest_actual_inverse_flat_defect_slot_price g z K u hd hQ hG a.succ k.succ
  unfold restScalarEuclideanDefect
  exact (rest_abs_sum_three _ _ (fun a=>rest_abs_sum_three _ _
    (fun k=>rest_abs_mul_two _ _ _ _ (H a k) (hE a k)))).trans_eq (by ring)

theorem rest_actual_same_potential_doubled_source
    (g B : Cov2) (φ : SpaceTimeModel→ℝ) (W : SpaceModel→ℝ) (x : SpaceModel) (z : SpaceTimeModel)
    (K b Ug Ud Uv Ub : ℝ) (r0 : 0<‖x‖) (hd : IsUnit (g z).det)
    (hQ : ∀ a b₁,|restWrittenMetricInv g z a b₁|≤K)
    (hG : ∀ a b₁,|g z a b₁-originalRestFlatMetric a b₁|≤Ug*‖x‖^(-b))
    (hD : ∀ a b₁ c,|restWrittenMetricFirst g z a b₁ c|≤Ud*‖x‖^(-1-b))
    (hV : ∀ a b₁ : Ix3,|restWrittenScalarSecond φ z a.succ b₁.succ|≤Uv*‖x‖^(-2-b))
    (hB : ∀ a b₁,|B z a b₁|≤Ub*‖x‖^(-1-b))
    (eq : graphCoreLaplacian W x=restWrittenPotentialSource g B z+restScalarEuclideanDefect g φ z) :
    |graphCoreLaplacian W x|≤(384*K^2*Ud*Ub+144*K*Ug*Uv)*‖x‖^(-2-2*b) := by
  let r := ‖x‖
  let u := Ug*r^(-b)
  let d := Ud*r^(-1-b)
  let v := Uv*r^(-2-b)
  let e := Ub*r^(-1-b)
  have S := rest_actual_potential_principal_source_price g B z K d e hQ hD hB
  have P := rest_actual_potential_Euclidean_defect_price g φ z K u v hd hQ hG hV
  rw [eq]
  refine ((abs_add_le ..).trans (add_le_add S P)).trans_eq ?_
  have e1 : r^(-1-b)*r^(-1-b)=r^(-2-2*b) := by
    rw [←Real.rpow_add r0,show (-1-b)+(-1-b)= -2-2*b by ring]
  have e2 : r^(-b)*r^(-2-b)=r^(-2-2*b) := by
    rw [←Real.rpow_add r0,show (-b)+(-2-b)= -2-2*b by ring]
  calc
    _=(384*K^2*Ud*Ub)*(r^(-1-b)*r^(-1-b))+
        (144*K*Ug*Uv)*(r^(-b)*r^(-2-b)) := by unfold d v u e; ring
    _=_ := by rw [e1,e2]; change _=(_)*r^(-2-2*b); ring

#print axioms rest_actual_three_field_metric_doubled_source
#print axioms rest_actual_same_potential_doubled_source
end
end EMClassification.Tod3.RestHarmonic
