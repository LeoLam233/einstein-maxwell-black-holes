import integration_tod3.RecoveryActualGloballyFixedEqualityBranch
import integration_tod3.RecoveryActualAxialOriginalElectricTangency
import integration_tod3.PairedFluxFourBound

/-! Select the actual axial-electric constant from one
original inner approach: the same lapse and Killing norm
go to zero, the original D stays above a positive constant,
and the very same electric field remains bounded. No new
outer angular gauge or independent limit of X is needed. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10500000

theorem actual_axial_electric_vanishes_on_true_D_lower_bound_inner_approach
    (N f D : ℕ→ℝ) (X E : ℕ→Tangent) (d P : ℝ) (d0 : 0<d) (P0 : 0≤P)
    (dL : ∀ n,d≤D n) (Ebound : ∀ n,sq3 (E n)≤P)
    (read : ∀ n,sq3 (X n)=N n^2-f n/D n)
    (n0 : Tendsto N atTop (𝓝 0)) (f0 : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n=>(dot3 (E n) (X n))^2) atTop (𝓝 0) := by
  let q := fun n=>P*(N n^2+|f n|/d)
  have ub (n : ℕ) : (dot3 (E n) (X n))^2≤q n := by
    have h := dotEuclidean_cauchy (E n) (X n)
    have X0 := norm_sq3_nonneg (X n)
    have fD : -(f n/D n)≤|f n|/d := by
      have dp : 0<D n := d0.trans_le (dL n)
      calc
        _=(-f n)/D n := (neg_div _ _).symm
        _≤|f n|/D n := div_le_div_of_nonneg_right (neg_le_abs _) dp.le
        _≤|f n|/d := div_le_div_of_nonneg_left (abs_nonneg _) d0 (dL n)
    have Xb : sq3 (X n)≤N n^2+|f n|/d := by rw [read n]; linarith only [fD]
    exact h.trans ((mul_le_mul_of_nonneg_right (Ebound n) X0).trans (mul_le_mul_of_nonneg_left Xb P0))
  have fz : Tendsto (fun n=>|f n|/d) atTop (𝓝 0) := by simpa using f0.abs.div_const d
  have nz : Tendsto (fun n=>N n^2) atTop (𝓝 0) := by simpa using n0.pow 2
  have qz : Tendsto q atTop (𝓝 0) := by simpa only [q,add_zero,mul_zero] using (nz.add fz).const_mul P
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds qz
    (Eventually.of_forall fun n=>sq_nonneg (dot3 (E n) (X n))) (Eventually.of_forall ub)

theorem actual_original_axial_electric_constant_is_zero_on_same_connected_side
    {M : Type*} [TopologicalSpace M] (A : ActualSpatialMetricAtlas M)
    (W : Set M) (Wo : IsOpen W) (Wp : IsPreconnected W) (ν : M→ℝ)
    (νd : ∀ p y,y∈A.halfWrittenTarget W p→
      HasFDerivAt (ν∘(A.chart p).symm) (0 : SpaceModel→L[ℝ]ℝ) y)
    (a : ℕ→M) (aW : ∀ n,a n∈W)
    (N f D : ℕ→ℝ) (X E : ℕ→Tangent) (d P : ℝ) (d0 : 0<d) (P0 : 0≤P)
    (dL : ∀ n,d≤D n) (Ebound : ∀ n,sq3 (E n)≤P)
    (read : ∀ n,sq3 (X n)=N n^2-f n/D n)
    (ell : ∀ n,ν (a n)=dot3 (E n) (X n))
    (n0 : Tendsto N atTop (𝓝 0)) (f0 : Tendsto f atTop (𝓝 0)) :
    EqOn ν (fun _=>0) W := by
  have V := actual_written_zero_derivative_is_one_constant_on_connected_original_side A W Wo Wp ν νd
  have Z := actual_axial_electric_vanishes_on_true_D_lower_bound_inner_approach N f D X E d P d0 P0
    dL Ebound read n0 f0
  intro x hx
  have R : (fun n=>(dot3 (E n) (X n))^2)=(fun _=>ν x^2) := by
    funext n
    rw [←ell n,V (a n) (aW n) x hx]
  rw [R] at Z
  have K : ν x^2=0 := tendsto_nhds_unique tendsto_const_nhds Z
  change ν x=0
  nlinarith only [K]

#print axioms actual_axial_electric_vanishes_on_true_D_lower_bound_inner_approach
#print axioms actual_original_axial_electric_constant_is_zero_on_same_connected_side
end
end EMClassification.Tod3.Recovery