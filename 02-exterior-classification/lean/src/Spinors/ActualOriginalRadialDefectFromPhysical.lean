import integration_tod3.SpinActualReflectionTransportSquare
import integration_tod3.SpinActualNativeSquaredAmplitudePropagation
import integration_tod3.SpinActualOuterUniformMetricVolume
import integration_tod3.PairedFluxFourBound

/-! Pay the radial error on the true physical selected end, where
the squared speed of r∂r is uniformly bounded in the same h.
No coordinate Euclidean size of r∂r is substituted for h-length. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry SpinEnd
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11700000

theorem actual_native_real_differential_reads_same_frame_duality
    (h : SpatialCov2) (u : SpaceModel→ℝ) (x w : SpaceModel)
    (sy : ∀ a b,h x a b=h x b a)
    (po : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v) :
    (fderiv ℝ u x) w=
      dot3 (actualNativeFrameD h u x) ((actualSpinCoframe (h x)).mulVec w.ofLp) :=
  (actual_spin_native_directional_derivative_transfers h u x w sy po).symm

theorem actual_native_radial_defect_paid_by_same_scalar_gradient
    (h : SpatialCov2) (E : SpaceModel→Tangent) (u : SpaceModel→ℝ) (x w : SpaceModel)
    (sy : ∀ a b,h x a b=h x b a)
    (po : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v)
    (B : ℝ) (speed : sq3 ((actualSpinCoframe (h x)).mulVec w.ofLp)≤B) :
    (2*(fderiv ℝ u x) w-u x*(actualNativeElectricCoefficient h E x w/2))^2≤
      B*scalarGradError (u x) (actualNativeFrameD h u x) (E x) := by
  let W := (actualSpinCoframe (h x)).mulVec w.ofLp
  let V := (2:ℝ) • actualNativeFrameD h u x-u x • E x
  rw [actual_native_real_differential_reads_same_frame_duality h u x w sy po,
    actual_spin_native_electric_reads_moving_vector]
  have H : 2*dot3 (actualNativeFrameD h u x) W-u x*(2*dot3 (E x) W/2)=dot3 V W := by
    simp only [V,dot3,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  change (2*dot3 (actualNativeFrameD h u x) W-u x*(2*dot3 (E x) W/2))^2≤B*sq3 V
  rw [H,mul_comm B]
  exact (dotEuclidean_cauchy V W).trans (mul_le_mul_of_nonneg_left speed (norm_sq3_nonneg _))

theorem actual_scaled_h_real_upper_slots_price_true_end_radial_speed
    (h : SpatialCov2) (y : SpaceModel) (hy : 0<‖y‖)
    (H : ∀ i j,|(‖y‖^2 • h y) i j|≤2) :
    spinPhysicalQuadratic (h y) y.ofLp≤18 := by
  let r := ‖y‖
  let K := r^2 • h y
  have Z (i : Ix3) : |y i|≤r := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  have b (i j : Ix3) : y i*K i j*y j≤2*r^2 := by
    have G := mul_le_mul (mul_le_mul (Z i) (H i j) (abs_nonneg _) (norm_nonneg _))
      (Z j) (abs_nonneg _) (by positivity : 0≤r*2)
    rw [←abs_mul,←abs_mul] at G
    exact (le_abs_self _).trans (G.trans_eq (by ring))
  have S : (∑ i : Ix3,∑ j : Ix3,y i*K i j*y j)≤18*r^2 := by
    have G := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>Finset.sum_le_sum (s:=Finset.univ) (fun j _=>b i j))
    refine G.trans_eq ?_
    simp
    ring
  have q : (∑ i : Ix3,∑ j : Ix3,y i*K i j*y j)=r^2*spinPhysicalQuadratic (h y) y.ofLp := by
    unfold spinPhysicalQuadratic
    simp only [K,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_three]
    ring
  rw [q] at S
  exact le_of_mul_le_mul_left (S.trans_eq (by ring)) (sq_pos_of_pos hy)

#print axioms actual_native_real_differential_reads_same_frame_duality
#print axioms actual_native_radial_defect_paid_by_same_scalar_gradient
#print axioms actual_scaled_h_real_upper_slots_price_true_end_radial_speed
end
end EMClassification.Tod3.SpinClifford
