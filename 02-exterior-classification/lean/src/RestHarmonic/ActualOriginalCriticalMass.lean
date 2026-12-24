import integration_tod3.RestActualPhysicalFiniteNewtonIteration
import integration_tod3.RestActualHarmonicMassIntegrated

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 RestNewton ChartCovariance
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def RestActualCriticalPhysicalData.filled
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (k : RestPhysicalComponent) : SpaceModel→ℝ :=
  restOuterFilledTail L.radius (C.state τ k)

def RestActualCriticalPhysicalData.coefficient
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (k : RestPhysicalComponent) : ℝ :=
  actualRestCriticalCoefficient (L.filled k)

theorem rest_actual_true_spatial_harmonic_density_on_original_stationary_chart
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (z : SpaceTimeModel) (hz : z∈V) (j : Ix4) :
    (∑ k : Ix3,chartPartial (fun y=>originalHarmonicDensityInverse C.metric y k.succ j) z k.succ)=0 := by
  have hG (a b : Ix4) : ContDiffAt ℝ ∞ (fun y=>C.metric y a b) z :=
    (C.metricSmooth a b z hz).contDiffAt (C.isOpen.mem_nhds hz)
  have Z : matrixChartPartial C.metric z 0=0 := by
    ext a b
    exact C.stationaryMetric z hz a b
  have Q := original_harmonic_density_inverse_actual_derivative C.metric z 0 0 j hG (C.negativeDet z hz)
  rw [Z] at Q
  dsimp only at Q
  have T := C.harmonicDensity z hz j
  rw [Fin.sum_univ_succ] at T
  have U : chartPartial (fun y=>originalHarmonicDensityInverse C.metric y 0 j) z 0=0 := by
    rw [Q]
    simp
  rwa [U,zero_add] at T

theorem rest_actual_harmonic_critical_coefficient_is_isotropic
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V) :
    let B (i j : Ix4) := L.coefficient (Sum.inl (i,j))
    (∀ i : Ix3,B 0 i.succ=0 ∧ B i.succ 0=0) ∧
      (∀ i j : Ix3,B i.succ j.succ=if i=j then B 0 0 else 0) := by
  let R := L.radius
  let R₀ := max (2*R+1) (max (S+1) 2)
  have R₂ : 2≤R₀ := (le_max_right _ _).trans (le_max_right _ _)
  have S₀ : S<R₀ := (lt_add_one _).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have R1 : 2*R<R₀ := (lt_add_one _).trans_le (le_max_left _ _)
  let W (i j : Ix4) := L.filled (Sum.inl (i,j))
  have Ws (i j : Ix4) : W i j=W j i := by
    funext x
    have Sg : C.metric (restTimeWrittenSlice τ x) i j=C.metric (restTimeWrittenSlice τ x) j i :=
      congrArg (fun G : Matrix Ix4 Ix4 ℝ=>G j i) (C.symmetric (restTimeWrittenSlice τ x))
    have Sf : originalRestFlatMetric i j=originalRestFlatMetric j i := by
      have H : originalRestFlatMetric.transpose=originalRestFlatMetric := by
        unfold originalRestFlatMetric
        rw [Matrix.diagonal_transpose]
      exact congrArg (fun G : Matrix Ix4 Ix4 ℝ=>G j i) H
    change (1-actualNewtonEnergyScaledCut R x)*
      (C.metric (restTimeWrittenSlice τ x) i j-originalRestFlatMetric i j)=
      (1-actualNewtonEnergyScaledCut R x)*(C.metric (restTimeWrittenSlice τ x) j i-originalRestFlatMetric j i)
    rw [Sg,Sf]
  exact rest_actual_harmonic_mass_from_same_critical_fields C.metric W τ R₀ 1 R₂
    (fun i j=>L.initialPrice (Sum.inl (i,j))) (fun i j=>L.sourcePrice (Sum.inl (i,j)))
    (fun i j=>L.initial _) (fun i j=>L.critical _) Ws
    (fun x hx i j=>rest_actual_outer_filled_tail_same_germ R L.radius_pos _ x (R1.trans_le hx))
    (fun x hx i j=>by
      have hy := tail x (S₀.trans_le hx)
      exact (C.metricSmooth i j _ hy).contDiffAt (C.isOpen.mem_nhds hy))
    (fun x hx=>C.negativeDet _ (tail x (S₀.trans_le hx)))
    (fun x hx=>rest_actual_true_spatial_harmonic_density_on_original_stationary_chart C _
      (tail x (S₀.trans_le hx)))

#print axioms rest_actual_true_spatial_harmonic_density_on_original_stationary_chart
#print axioms rest_actual_harmonic_critical_coefficient_is_isotropic
end
end EMClassification.Tod3.RestHarmonic