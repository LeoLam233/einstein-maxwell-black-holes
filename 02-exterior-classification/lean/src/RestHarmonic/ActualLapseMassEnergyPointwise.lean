import TOD4_HORIZONTAL_ACTUAL_INTRINSIC_DENSITY_DIVERGENCE_R4
import integration_tod3.RestActualSpatialInverseEllipticity

/-! C30R (masspositive), pointwise part. The exact product
divergence is made on the same real positive graph metric,
not a formal replacement by a Euclidean current. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 SpinClifford
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def restMassNativeGradient (h : SpatialCov2) (N : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3) : ℝ :=
  ∑ j : Ix3,((h x)⁻¹) i j*normCutSpatialPartial N x j

def restMassNativeLapseLaplacian (h : SpatialCov2) (N : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  actualHorizontalIntrinsicDivergence h (restMassNativeGradient h N) x

def restMassNativeLapseCurrent (h : SpatialCov2) (N : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3) : ℝ :=
  N x*restMassNativeGradient h N x i

def restMassNativeLapseEnergy (h : SpatialCov2) (N Q : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  (∑ i : Ix3,normCutSpatialPartial N x i*restMassNativeGradient h N x i)+N x^2*Q x

theorem rest_actual_original_lapse_product_current
    (h : SpatialCov2) (N Q : SpaceModel→ℝ) (x : SpaceModel)
    (hN : DifferentiableAt ℝ N x)
    (hG : ∀ i,DifferentiableAt ℝ (fun y=>restMassNativeGradient h N y i) x)
    (hPDE : restMassNativeLapseLaplacian h N x=Q x*N x) :
    actualHorizontalIntrinsicDivergence h (restMassNativeLapseCurrent h N) x=
      restMassNativeLapseEnergy h N Q x := by
  let Z := restMassNativeGradient h N
  let Δ := actualHorizontalIntrinsicDivergence h
  let D := fun u k=>normCutSpatialPartial u x k
  let c := fun i k=>normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis k) i
  have P (i : Ix3) : D (fun y=>N y*Z y i) i=N x*D (fun y=>Z y i) i+D N i*Z x i := by
    have E := (hN.hasFDerivAt.mul (hG i).hasFDerivAt).fderiv
    change fderiv ℝ (fun y=>N y*Z y i) x=_ at E
    unfold D normCutSpatialPartial
    rw [E,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  have E : Δ (restMassNativeLapseCurrent h N) x=
      N x*Δ Z x+∑ i : Ix3,D N i*Z x i := by
    unfold Δ actualHorizontalIntrinsicDivergence
    change (∑ i : Ix3,(D (fun y=>N y*Z y i) i+∑ k : Ix3,c i k*(N x*Z x k)))=
      N x*(∑ i : Ix3,(D (fun y=>Z y i) i+∑ k : Ix3,c i k*Z x k))+(∑ i : Ix3,D N i*Z x i)
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _=>?_ )
    rw [P,mul_add,Finset.mul_sum]
    have h (k : Ix3) : c i k*(N x*Z x k)=N x*(c i k*Z x k) := by ring
    simp only [h]
    ring
  change Δ Z x=Q x*N x at hPDE
  change Δ (restMassNativeLapseCurrent h N) x = _
  rw [E,hPDE]
  unfold restMassNativeLapseEnergy Z D
  ring

theorem rest_actual_original_lapse_energy_reads_actual_density_divergence
    (h : SpatialCov2) (N Q : SpaceModel→ℝ) (x : SpaceModel)
    (hdet : 0<(h x).det) (hD : ∀ a b,DifferentiableAt ℝ (fun y=>h y a b) x)
    (hs : ∀ᶠ y in 𝓝 x,(h y).transpose=h y)
    (hN : DifferentiableAt ℝ N x)
    (hG : ∀ i,DifferentiableAt ℝ (fun y=>restMassNativeGradient h N y i) x)
    (hPDE : restMassNativeLapseLaplacian h N x=Q x*N x) :
    (∑ i : Ix3,normCutSpatialPartial
      (fun y=>actualHorizontalChartDensity h y*restMassNativeLapseCurrent h N y i) x i)=
    actualHorizontalChartDensity h x*restMassNativeLapseEnergy h N Q x := by
  have E := actualHorizontal_density_divergence_true h (restMassNativeLapseCurrent h N) x hdet hD hs
    (fun i=>hN.mul (hG i))
  simp only [actualHorizontal_axes_same_as_intrinsic] at E
  exact E.trans (congrArg (fun v=>actualHorizontalChartDensity h x*v)
    (rest_actual_original_lapse_product_current h N Q x hN hG hPDE))

theorem rest_actual_original_lapse_energy_nonnegative
    (h : SpatialCov2) (N Q : SpaceModel→ℝ) (x : SpaceModel)
    (hPos : ∀ u : Ix3→ℝ,0≤spinPhysicalQuadratic (h x)⁻¹ u) (Q0 : 0≤Q x) :
    0≤restMassNativeLapseEnergy h N Q x := by
  have A := hPos (normCutSpatialPartial N x)
  have E : (∑ i : Ix3,normCutSpatialPartial N x i*restMassNativeGradient h N x i)=
      spinPhysicalQuadratic (h x)⁻¹ (normCutSpatialPartial N x) := by
    unfold restMassNativeGradient spinPhysicalQuadratic
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
  unfold restMassNativeLapseEnergy
  rw [E]
  exact add_nonneg A (mul_nonneg (sq_nonneg _) Q0)

theorem rest_actual_original_lapse_energy_nonzero_from_true_gradient
    (h : SpatialCov2) (N Q : SpaceModel→ℝ) (x : SpaceModel)
    (hPos : ∀ u : Ix3→ℝ,u≠0→0<spinPhysicalQuadratic (h x)⁻¹ u)
    (hN : normCutSpatialPartial N x≠0) (Q0 : 0≤Q x) :
    0<restMassNativeLapseEnergy h N Q x := by
  have A := hPos _ hN
  have E : (∑ i : Ix3,normCutSpatialPartial N x i*restMassNativeGradient h N x i)=
      spinPhysicalQuadratic (h x)⁻¹ (normCutSpatialPartial N x) := by
    unfold restMassNativeGradient spinPhysicalQuadratic
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
  unfold restMassNativeLapseEnergy
  rw [E]
  exact add_pos_of_pos_of_nonneg A (mul_nonneg (sq_nonneg _) Q0)

#print axioms rest_actual_original_lapse_product_current
#print axioms rest_actual_original_lapse_energy_reads_actual_density_divergence
#print axioms rest_actual_original_lapse_energy_nonzero_from_true_gradient
end
end EMClassification.Tod3.RestHarmonic
