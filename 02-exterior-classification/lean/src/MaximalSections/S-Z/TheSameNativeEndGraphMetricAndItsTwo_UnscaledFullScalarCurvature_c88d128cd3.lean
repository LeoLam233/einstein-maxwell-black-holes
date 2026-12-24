import integration_tod3.SpinActualNativeFullScalarCurvature
import TOD2_NORM_SPATIAL_CHRISTOFFEL_DERIV_R5
import TOD2_NORM_AF_INVERSE_DERIV_R2

namespace EMClassification.Tod4
open Set Matrix
open EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- Uniform two-coordinate-jet prices of the same induced metric h
bound its actual full intrinsic scalar curvature on the whole chart.
The radius rescales the chart, not the metric. The inverse derivative
is derived from that same h; the output is the scalar whose chart
transport occurs in the genuine Gauss/Dirac book. -/
theorem c30rTod5_the_same_original_end_metric_two_jet_and_inverse_value_pay_its_full_native_scalar_curvature
    (h : SpatialCov2) (O : Set SpaceModel) (Oo : IsOpen O)
    (hs : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) O)
    (sy : ∀ y∈O,∀ i j,h y i j=h y j i)
    (spd : ∀ y∈O,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (H A C : ℝ) (H₀ : 0≤H) (A₀ : 0≤A)
    (i0 : ∀ x∈O,∀ i j,|((h x)⁻¹) i j|≤H)
    (h1 : ∀ x∈O,∀ i j k,|normCutSpatialPartial (fun z=>h z i j) x k|≤A)
    (h2 : ∀ x∈O,∀ i j k l,
      |fderiv ℝ (fun y=>normCutSpatialPartial (fun z=>h z i j) y k) x (endUnitAxis l)|≤C) :
    let B := 9*H^2*A
    let G := (9/2)*H*A
    let dG := (9/2)*(B*A+H*C)
    ∀ x∈O,|actualNativeFullScalarCurvature h x|≤27*(2*dG+6*G^2)*H := by
  intro B G dG x X
  have unit (y : SpaceModel) (Y : y∈O) : IsUnit (h y).det :=
    actual_native_spin_h_det_unit (h y) (sy y Y) (spd y Y)
  have hC (i j : Ix3) : ContDiffAt ℝ (1+1) (fun y=>h y i j) x :=
    ((hs i j).contDiffAt (Oo.mem_nhds X)).of_le (by simp)
  have idiff (i j : Ix3) : DifferentiableAt ℝ (fun y=>((h y)⁻¹) i j) x :=
    ((actual_native_spin_inverse_h_smooth O h hs sy spd i j).contDiffAt
      (Oo.mem_nhds X)).differentiableAt (by simp)
  have i1 (d i j : Ix3) :
      |fderiv ℝ (fun y=>((h y)⁻¹) i j) x (endUnitAxis d)|≤B := by
    have Q := congrFun (congrFun (norm_original_spatial_inverse_directional h O Oo hs unit x (endUnitAxis d) X) i) j
    rw [Q,Matrix.neg_apply,abs_neg]
    change |∑ k,(∑ l,((h x)⁻¹) i l*(fderiv ℝ (fun y=>h y l k) x (endUnitAxis d)))*((h x)⁻¹) k j|≤B
    simp_rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑ k,∑ l,|((h x)⁻¹) i l*(fderiv ℝ (fun y=>h y l k) x (endUnitAxis d))*((h x)⁻¹) k j| :=
        Finset.sum_le_sum (fun k _=>Finset.abs_sum_le_sum_abs _ _)
      _≤∑ _k : Ix3,∑ _l : Ix3,H*A*H := by
        apply Finset.sum_le_sum
        intro k _
        apply Finset.sum_le_sum
        intro l _
        rw [abs_mul,abs_mul]
        exact mul_le_mul (mul_le_mul (i0 x X i l) (h1 x X l k d) (abs_nonneg _) H₀)
          (i0 x X k j) (abs_nonneg _) (mul_nonneg H₀ A₀)
      _=B := by simp [B]; ring
  have Γ0 (i j k : Ix3) :
      |normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis j) k|≤G :=
    norm_original_true_spatial_Christoffel_price h x H A H₀ A₀ (i0 x X) (h1 x X) k i j
  have Γ1 (d i j k : Ix3) :
      |fderiv ℝ (fun y=>normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis j) k) x (endUnitAxis d)|≤dG :=
    norm_original_intrinsic_gamma_derivative_price h x (endUnitAxis d) k i j hC idiff H B A C
      H₀ (by dsimp only [B]; positivity) (i0 x X) (i1 d) (h1 x X) (fun a b c=>h2 x X a b c d)
  have reg (i j : Ix3) :
      DifferentiableAt ℝ (fun y=>normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis j)) x :=
    (norm_cut_intrinsic_connection_actual_smooth_at h O Oo hs unit x (endUnitAxis i) (endUnitAxis j) X).differentiableAt (by simp)
  let M := 2*dG+6*G^2
  have R (i j k l : Ix3) : |actualNativeOriginalRiemannMatrix h i j x k l|≤M :=
    norm_cut_intrinsic_coordinate_curvature_price h x G dG (by dsimp only [G]; positivity) Γ0 Γ1 reg i j l k
  have M₀ : 0≤M := (abs_nonneg _).trans (R 0 0 0 0)
  unfold actualNativeFullScalarCurvature
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _≤∑ i : Ix3,∑ j : Ix3,∑ k : Ix3,|actualNativeOriginalRiemannMatrix h i j x i k*((h x)⁻¹) k j| := by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _=>Finset.abs_sum_le_sum_abs _ _))
    _≤∑ _i : Ix3,∑ _j : Ix3,∑ _k : Ix3,M*H := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul (R i j i k) (i0 x X k j) (abs_nonneg _) M₀
    _=27*(2*dG+6*G^2)*H := by simp [M]; ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_end_metric_two_jet_and_inverse_value_pay_its_full_native_scalar_curvature