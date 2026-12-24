import TOD2_NORM_ACTUAL_RADIAL_CENTER_R3
import TOD2_NORM_TRANSVERSE_PHYSICAL_WEIGHT_INTEGRABLE_R2

/-! C30R L574–577. Compute the physical radial divergence
including the removable origin, on the exact whole-plane
multiplier used in the angular circulation estimate. -/
namespace EMClassification
open Set Filter Function
open scoped Topology
noncomputable section
set_option maxRecDepth 4150
set_option maxHeartbeats 2350000

theorem norm_radial_euclidean_square_hasFDerivAt (x : NormPlane) :
    let P := ContinuousLinearMap.fst ℝ ℝ ℝ
    let Q := ContinuousLinearMap.snd ℝ ℝ ℝ
    HasFDerivAt normNullEuclideanSquare ((x.1 • P+x.1 • P)+(x.2 • Q+x.2 • Q)) x := by
  intro P Q
  have h₁ : HasFDerivAt (fun y:NormPlane=>y.1) P x := P.hasFDerivAt
  have h₂ : HasFDerivAt (fun y:NormPlane=>y.2) Q x := Q.hasFDerivAt
  have D := (h₁.mul h₁).add (h₂.mul h₂)
  change HasFDerivAt (fun y:NormPlane=>y.1*y.1+y.2*y.2) _ x at D
  have eq : normNullEuclideanSquare=(fun y:NormPlane=>y.1*y.1+y.2*y.2) :=
    funext (fun _=>by simp [normNullEuclideanSquare,pow_two])
  rw [eq]
  exact D

theorem norm_radial_Euclidean_square_pos (x : NormPlane) (hx : x≠0) :
    0<normNullEuclideanSquare x := by
  by_contra! n
  have n' : x.1^2+x.2^2≤0 := n
  have a : x.1=0 := by nlinarith only [n',sq_nonneg x.2]
  have b : x.2=0 := by nlinarith only [n',sq_nonneg x.1]
  exact hx (Prod.ext a b)

theorem norm_actual_radial_vector_raw_divergence (Z δ : ℝ) (hZ : 0<Z) (x : NormPlane) :
    DifferentiableAt ℝ (normActualRadialVector Z δ) x ∧
    normDiv (normActualRadialVector Z δ) x=
      (δ/Z^2)*(1+normNullEuclideanSquare x/Z^2)^(-δ/2-1) := by
  by_cases hx : x=0
  · subst x
    have d := norm_actual_radial_vector_hasFDerivAt_origin Z δ hZ
    refine ⟨d.differentiableAt,?_⟩
    unfold normDiv
    rw [d.fderiv]
    norm_num [normNullEuclideanSquare,ContinuousLinearMap.id_apply,Real.one_rpow]
    ring
  have hu := norm_radial_Euclidean_square_pos x hx
  let S := normNullEuclideanSquare
  let a := normActualRadialCoefficient Z δ
  have reg := norm_null_radial_first_derivative_book (δ:=δ) hZ hu
  have E : a=ᶠ[𝓝 (S x)] normNullRadialCoefficient Z δ := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with y hy
    exact norm_actual_radial_coefficient_eq_offzero Z δ y (ne_of_gt hy)
  have hA := reg.1.hasDerivAt.congr_of_eventuallyEq E
  have d := hA.comp_hasFDerivAt x (norm_radial_euclidean_square_hasFDerivAt x)
  have da : DifferentiableAt ℝ (fun y=>a (S y)) x := d.differentiableAt
  refine ⟨da.smul differentiableAt_id,?_⟩
  change normDiv (fun y=>a (S y) • id y) x=_
  rw [norm_div_smul da differentiableAt_id,norm_div_id]
  have row : normDot (normGrad (fun y=>a (S y)) x) x =
      2*(S x)*deriv (normNullRadialCoefficient Z δ) (S x) := by
    unfold normDot normGrad
    have fd := d.fderiv
    change fderiv ℝ (fun y=>a (S y)) x=_ at fd
    rw [fd]
    have A₁ : (ContinuousLinearMap.fst ℝ ℝ ℝ) (1,0)=1 := rfl
    have A₂ : (ContinuousLinearMap.fst ℝ ℝ ℝ) (0,1)=0 := rfl
    have B₁ : (ContinuousLinearMap.snd ℝ ℝ ℝ) (1,0)=0 := rfl
    have B₂ : (ContinuousLinearMap.snd ℝ ℝ ℝ) (0,1)=1 := rfl
    simp [smul_apply,add_apply,smul_eq_mul,A₁,A₂,B₁,B₂,S,normNullEuclideanSquare]
    ring
  rw [id_eq,row]
  have off : a (S x)=normNullRadialCoefficient Z δ (S x) :=
    norm_actual_radial_coefficient_eq_offzero Z δ (S x) hu.ne'
  rw [off]
  have price := reg.2.2
  change (S x)*deriv (normNullRadialCoefficient Z δ) (S x)=
      δ/(2*Z^2)*(1+(S x)/Z^2)^(-δ/2-1)-normNullRadialCoefficient Z δ (S x) at price
  change 2*S x*deriv (normNullRadialCoefficient Z δ) (S x)+
    normNullRadialCoefficient Z δ (S x)*2=δ/Z^2*(1+S x/Z^2)^(-δ/2-1)
  linarith only [price,show δ/Z^2*(1+S x/Z^2)^(-δ/2-1)=
    2*(δ/(2*Z^2)*(1+S x/Z^2)^(-δ/2-1)) by ring]

theorem norm_actual_radial_divergence_weight (Z δ : ℝ) (hZ : 0<Z) (x : NormPlane) :
    normDiv (normActualRadialVector Z δ) x=δ*Z^δ*normTransverseWeight Z δ x := by
  rw [(norm_actual_radial_vector_raw_divergence Z δ hZ x).2]
  let R := normTransverseRadius Z x
  have r : 0<R := norm_transverse_physical_radius_pos Z hZ x
  have R₂ : R^2=Z^2+normNullEuclideanSquare x := by
    unfold R normTransverseRadius normNullEuclideanSquare
    rw [Real.sq_sqrt (by positivity)]
    ring
  have base : 1+normNullEuclideanSquare x/Z^2=(R/Z)^((2:ℕ):ℝ) := by
    rw [Real.rpow_natCast,div_pow,R₂]
    field_simp [hZ.ne']
  have zpower : Z^(2+δ:ℝ)=Z^2*Z^δ := by
    rw [Real.rpow_add hZ,Real.rpow_two]
  rw [base,←Real.rpow_mul (div_nonneg r.le hZ.le)]
  norm_cast
  change (δ/Z^2)*(R/Z)^((2:ℝ)*(-δ/2-1))=δ*Z^δ*R^(-2-δ:ℝ)
  rw [show (2:ℝ)*(-δ/2-1)=-(2+δ) by ring,Real.div_rpow r.le hZ.le,
    Real.rpow_neg hZ.le,zpower,div_inv_eq_mul,show -(2+δ)= -2-δ by ring]
  field_simp [hZ.ne']

end
end EMClassification
#print axioms EMClassification.norm_actual_radial_vector_raw_divergence
#print axioms EMClassification.norm_actual_radial_divergence_weight

