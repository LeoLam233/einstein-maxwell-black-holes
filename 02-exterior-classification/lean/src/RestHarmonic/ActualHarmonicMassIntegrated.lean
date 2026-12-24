import integration_tod3.RestNewtonActualHarmonicFarRays
import integration_tod3.RestActualTrueHarmonicSlice
import TOD2_NORM_ACTUAL_HARMONIC_MONOPOLE_LIMIT_PRODUCER_R4

/-! One actual chart and one filled W determine the original metric
monopole. The same radii read the same physical inverse density
harmonic equations and the true Newton derivative in each slot. -/
namespace EMClassification.Tod3.RestHarmonic
open Filter Set Tod4 RestNewton
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def restActualMetricMonopole (W : Ix4→Ix4→SpaceModel→ℝ) : Matrix Ix4 Ix4 ℝ :=
  fun i j=>actualRestCriticalCoefficient (W i j)

theorem rest_radius_sequence_at_top (R0 : ℝ) :
    Tendsto (fun n : ℕ=>R0+(n:ℝ)) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro M
  obtain ⟨N,HN⟩ := exists_nat_gt (M-R0)
  filter_upwards [eventually_ge_atTop N] with n hn
  have he := (Nat.cast_le (α:=ℝ)).2 hn
  linarith only [he,HN]

set_option maxHeartbeats 850000 in
theorem rest_actual_harmonic_mass_from_same_critical_fields
    (g : Cov2) (W : Ix4→Ix4→SpaceModel→ℝ) (s R0 b : ℝ) (R2 : 2≤R0)
    (C A : Ix4→Ix4→ℝ)
    (init : ∀ i j,actualRestInitialJets (W i j) b (C i j))
    (f : ∀ i j,actualRestCriticalSourceBound (graphCoreLaplacian (W i j)) (A i j))
    (Wsym : ∀ i j,W i j=W j i)
    (hRead : ∀ x : SpaceModel,R0≤‖x‖→∀ i j,
      W i j=ᶠ[𝓝 x] fun y=>g (restTimeWrittenSlice s y) i j-originalRestFlatMetric i j)
    (hS : ∀ x : SpaceModel,R0≤‖x‖→∀ i j,
      ContDiffAt ℝ ∞ (fun y=>g y i j) (restTimeWrittenSlice s x))
    (hN : ∀ x : SpaceModel,R0≤‖x‖→(g (restTimeWrittenSlice s x)).det<0)
    (hH : ∀ x : SpaceModel,R0≤‖x‖→∀ j : Ix4,
      (∑ k : Ix3,chartPartial (fun y=>originalHarmonicDensityInverse g y k.succ j)
        (restTimeWrittenSlice s x) k.succ)=0) :
    let B := restActualMetricMonopole W
    (∀ i : Ix3,B 0 i.succ=0 ∧ B i.succ 0=0) ∧
      (∀ i j : Ix3,B i.succ j.succ=if i=j then B 0 0 else 0) := by
  let B := restActualMetricMonopole W
  let r (n : ℕ) := R0+(n:ℝ)
  let y (a : Ix3) (n : ℕ) := r n • endUnitAxis a
  let x (a : Ix3) (n : ℕ) := restTimeWrittenSlice s (y a n)
  have rt : Tendsto r atTop atTop := rest_radius_sequence_at_top R0
  have rf (n : ℕ) : R0≤r n := by dsimp [r]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have r0 (n : ℕ) : 0<r n := by linarith only [rf n,R2]
  have yy (a : Ix3) (n : ℕ) : R0≤‖y a n‖ := by
    rw [show ‖y a n‖=r n from (actual_rest_axis_length_and_slot (r n) (r0 n).le a a).1]
    exact rf n
  have Bsym (i j : Ix4) : B i j=B j i := congrArg actualRestCriticalCoefficient (Wsym i j)
  have H0 (a : Ix3) (i j : Ix4) : Tendsto (fun n=>W i j (y a n)) atTop (𝓝 0) := by
    have H := (actual_rest_critical_ray_same_metric_value (W i j) b (C i j) (A i j)
      (init i j) (f i j) a).comp rt
    change Tendsto (fun n=>r n*W i j (y a n)) atTop (𝓝 (B i j)) at H
    have I : Tendsto (fun n=>(r n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp rt
    have T := H.mul I
    rw [mul_zero] at T
    exact T.congr (fun n=>by
      field_simp [(r0 n).ne'])
  have GG (a : Ix3) (i j : Ix4) :
      Tendsto (fun n=>g (x a n) i j) atTop (𝓝 (originalRestFlatMetric i j)) := by
    have H := (H0 a i j).add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=>originalRestFlatMetric i j) atTop
        (𝓝 (originalRestFlatMetric i j)))
    rw [zero_add] at H
    exact H.congr (fun n=>by
      have E := (hRead (y a n) (yy a n) i j).eq_of_nhds
      change W i j (y a n)=g (x a n) i j-originalRestFlatMetric i j at E
      change W i j (y a n)+originalRestFlatMetric i j=g (x a n) i j
      rw [E,sub_add_cancel])
  have JJ (a k : Ix3) (i j : Ix4) :
      Tendsto (fun n=>r n^2*chartPartial (fun z=>g z i j) (x a n) k.succ) atTop
        (𝓝 ((if k=a then -B else 0) i j)) := by
    have L := (actual_rest_critical_ray_same_metric_derivative (W i j) b (C i j) (A i j)
      (init i j) (f i j) a k).comp rt
    change Tendsto (fun n=>r n^2*graphDir (endUnitAxis k) (W i j) (y a n))
      atTop (𝓝 (if k=a then -B i j else 0)) at L
    have h (n : ℕ) : graphDir (endUnitAxis k) (W i j) (y a n)=
        chartPartial (fun z=>g z i j) (x a n) k.succ :=
      rest_actual_cut_field_same_spatial_derivative (fun z=>g z i j) (W i j)
        (originalRestFlatMetric i j) s (y a n) ((hS (y a n) (yy a n) i j).differentiableAt (by simp))
        (hRead (y a n) (yy a n) i j) k
    have Q : (if k=a then -B i j else 0)=(if k=a then -B else 0) i j := by
      by_cases E : k=a <;> simp [E]
    rw [←Q]
    exact L.congr (fun n=>by rw [h n])
  exact original_actual_harmonic_monopole_from_true_metric_derivative_rays g B Bsym x
    (fun n=>r n^2) GG (fun a n=>hS (y a n) (yy a n))
    (fun a n=>hN (y a n) (yy a n)) JJ
    (fun a j n=>hH (y a n) (yy a n) j)

#print axioms rest_radius_sequence_at_top
#print axioms rest_actual_harmonic_mass_from_same_critical_fields
end
end EMClassification.Tod3.RestHarmonic
