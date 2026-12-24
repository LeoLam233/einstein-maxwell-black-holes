import integration_tod3.SpinActualNativeConformalFrame
import integration_tod3.SpinActualNativeSpinCurrent

/-! Actual conformal Christoffel coefficients in original coordinates.
The logarithmic one-form is not prescribed independently: it is
obtained from the derivative of the same positive multiplier. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

def nativeSpinConformalLogDifferential (ℓ : SpaceModel→ℝ) (x : SpaceModel) : Tangent :=
  fun i=>normCutSpatialPartial ℓ x i/ℓ x

theorem native_spin_scaled_metric_inverse (g : SpinRealMatrix) (l : ℝ) (l₀ : l≠0)
    (g₀ : IsUnit g.det) (lg₀ : IsUnit (l^2 • g).det) :
    (l^2 • g)⁻¹=(l^2)⁻¹ • g⁻¹ := by
  let B := l^2 • g
  let C := (l^2)⁻¹ • g⁻¹
  have E : B*C=1 := by
    change (l^2 • g)*((l^2)⁻¹ • g⁻¹)=1
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 l₀),
      one_smul,Matrix.mul_nonsing_inv _ g₀]
  change B⁻¹=C
  calc
    B⁻¹=B⁻¹*(B*C) := by rw [E,Matrix.mul_one]
    _=(B⁻¹*B)*C := (Matrix.mul_assoc _ _ _).symm
    _=C := by rw [Matrix.nonsing_inv_mul _ lg₀,Matrix.one_mul]

theorem native_spin_conformal_metric_partial
    (h : SpatialCov2) (ℓ : SpaceModel→ℝ) (x : SpaceModel) (l₀ : ℓ x≠0)
    (hl : DifferentiableAt ℝ ℓ x) (hh : ∀ a b,DifferentiableAt ℝ (fun y=>h y a b) x)
    (i a b : Ix3) :
    normCutSpatialPartial (fun y=>nativeSpinConformalMetric h ℓ y a b) x i=
      (ℓ x)^2*(normCutSpatialPartial (fun y=>h y a b) x i+
        2*nativeSpinConformalLogDifferential ℓ x i*h x a b) := by
  simp only [nativeSpinConformalMetric,Matrix.smul_apply,smul_eq_mul,pow_two]
  let L := fun y=>ℓ y*ℓ y
  have Ld : DifferentiableAt ℝ L x := hl.mul hl
  change normCutSpatialPartial (fun y=>L y*h y a b) x i=_
  rw [actual_native_spin_scalar_axis_mul L (fun y=>h y a b) x i Ld (hh a b)]
  change ((normCutSpatialPartial (fun y=>ℓ y*ℓ y) x i)*h x a b+_)=_
  rw [actual_native_spin_scalar_axis_mul ℓ ℓ x i hl hl]
  unfold nativeSpinConformalLogDifferential
  field_simp [l₀]
  ring

theorem actual_native_spin_conformal_Gamma
    (h : SpatialCov2) (ℓ : SpaceModel→ℝ) (x : SpaceModel) (lp : 0<ℓ x)
    (hl : DifferentiableAt ℝ ℓ x) (hh : ∀ a b,DifferentiableAt ℝ (fun y=>h y a b) x)
    (sym : ∀ a b,h x a b=h x b a)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v) (i k j : Ix3) :
    let e := nativeSpinConformalLogDifferential ℓ x
    actualNativeSpinGamma (nativeSpinConformalMetric h ℓ) i x k j=
      actualNativeSpinGamma h i x k j+e i*(1:SpinRealMatrix) k j+
        e j*(1:SpinRealMatrix) k i-((h x)⁻¹).mulVec e k*h x i j := by
  dsimp only
  let e := nativeSpinConformalLogDifferential ℓ x
  let B := nativeSpinConformalMetric h ℓ
  let V := (h x)⁻¹
  let D := fun a b c=>normCutSpatialPartial (fun y=>h y a b) x c
  have h₀ := actual_native_spin_h_det_unit (h x) sym pos
  have B₀ : IsUnit (B x).det := actual_native_spin_h_det_unit (B x)
    (fun a b=>by change (ℓ x)^2*h x a b=(ℓ x)^2*h x b a; rw [sym a b])
    (actual_native_spin_conformal_metric_positive (h x) (ℓ x) lp pos)
  have inv : (B x)⁻¹=((ℓ x)^2)⁻¹ • V := native_spin_scaled_metric_inverse (h x) (ℓ x) lp.ne' h₀ B₀
  have Dy (a b c : Ix3) : normCutSpatialPartial (fun y=>B y a b) x c=
      (ℓ x)^2*(D a b c+2*e c*h x a b) :=
    native_spin_conformal_metric_partial h ℓ x lp.ne' hl hh c a b
  unfold actualNativeSpinGamma
  rw [norm_original_true_spatial_Christoffel_axes,norm_original_true_spatial_Christoffel_axes]
  change (∑ m,((B x)⁻¹) k m*(normCutSpatialPartial (fun y=>B y j m) x i+
    normCutSpatialPartial (fun y=>B y i m) x j-normCutSpatialPartial (fun y=>B y i j) x m)/2)=_
  have T (m : Ix3) : ((B x)⁻¹) k m*(normCutSpatialPartial (fun y=>B y j m) x i+
      normCutSpatialPartial (fun y=>B y i m) x j-normCutSpatialPartial (fun y=>B y i j) x m)/2=
      V k m*(D j m i+D i m j-D i j m)/2+
        (e i*(V k m*h x m j)+e j*(V k m*h x m i)-V k m*e m*h x i j) := by
    rw [inv,Dy,Dy,Dy,sym j m,sym i m]
    change ((ℓ x)^2)⁻¹*V k m*((ℓ x)^2*(D j m i+2*e i*h x m j)+
      (ℓ x)^2*(D i m j+2*e j*h x m i)-(ℓ x)^2*(D i j m+2*e m*h x i j))/2=
      V k m*(D j m i+D i m j-D i j m)/2+
        (e i*(V k m*h x m j)+e j*(V k m*h x m i)-V k m*e m*h x i j)
    field_simp [lp.ne']
    ring
  simp only [T,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul]
  have M : V*h x=(1:SpinRealMatrix) := Matrix.nonsing_inv_mul _ h₀
  have eq (a : Ix3) : (∑ m,V k m*h x m a)=(1:SpinRealMatrix) k a := by
    rw [←Matrix.mul_apply,M]
  simp only [eq,Matrix.mulVec,dotProduct]
  abel

#print axioms native_spin_scaled_metric_inverse
#print axioms native_spin_conformal_metric_partial
#print axioms actual_native_spin_conformal_Gamma
end
end EMClassification.Tod3.SpinClifford
