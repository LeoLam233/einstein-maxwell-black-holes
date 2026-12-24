import TOD4_DEGENERATE_END_ACTUAL_NH_SAME_NATIVE_DILATION_R3
import TOD4_DEGENERATE_END_ACTUAL_NH_PHYSICAL_COMPONENT_JETS_CLOSED_R3

/-! The same physical Einstein--Maxwell equations are evaluated
on the actual original dilated fields; no equations are imposed
on their jet limit, and no second chosen solution is involved. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.ChartCovariance WedgeEdge
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNH_same_lorentz_determinant_in_native_dilation
    (a : ℝ) (A : a≠0) (g : Cov2) (x : SpaceTimeModel) :
    (actualCoordinatePull (actualNHDilation a) g x).det=(g (actualNHDilation a x)).det := by
  unfold actualCoordinatePull
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    actualNH_same_native_dilation_orientation a A x,one_mul,mul_one]

theorem actualNH_same_native_scaled_physical_solution_closes_on_limit
    (Ω : Set SpaceTimeModel) (Ωo : IsOpen Ω) (g F G B : Cov2)
    (Cg : ∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) Ω)
    (CF : ∀ i j,ContDiffOn ℝ ∞ (fun y=>F y i j) Ω)
    (sym : ∀ y,(g y).transpose=g y) (alt : ∀ y∈Ω,(F y).transpose= -F y)
    (det : ∀ y∈Ω,(g y).det<0) (law : ∀ y∈Ω,EinsteinMaxwellAt g F y)
    (a : ℕ→ℝ) (P : ∀ n,0<a n) (x : SpaceTimeModel)
    (inΩ : ∀ n,actualNHDilation (a n) x∈Ω) (detG : (G x).det<0) :
    let gₙ := fun n=>actualCoordinatePull (actualNHDilation (a n)) g
    let Fₙ := fun n=>actualCoordinatePull (actualNHDilation (a n)) F
    (∀ i j,ActualNHScalarFirstJetConvergence x (fun n y=>gₙ n y i j) (fun y=>G y i j)) →
    (∀ i j k,ActualNHScalarFirstJetConvergence x
      (fun n y=>chartPartial (fun z=>gₙ n z i j) y k) (fun y=>chartPartial (fun z=>G z i j) y k)) →
    (∀ i j,ActualNHScalarFirstJetConvergence x (fun n y=>Fₙ n y i j) (fun y=>B y i j)) →
    EinsteinMaxwellAt G B x := by
  dsimp only
  intro Hg Hd HF
  let d := fun n=>actualNHDilation (a n)
  have dc (n : ℕ) : Continuous (d n) := by
    have e : (fun z=>gncActualFourQuadrantBoostCL (a n)⁻¹ z)=d n :=
      funext (gnc_actual_four_quadrant_boost_is_same_linear_map (a n)⁻¹)
    rw [←e]
    exact (gncActualFourQuadrantBoostCL (a n)⁻¹).continuous
  have sol (n : ℕ) : EinsteinMaxwellAt (actualCoordinatePull (d n) g)
      (actualCoordinatePull (d n) F) x :=
    actualNH_same_native_dilation_transports_physical_electrovac (a n) (P n).ne' g F
      ((d n) ⁻¹' Ω) Ω (Ωo.preimage (dc n)) Ωo (fun y Y=>Y) Cg CF sym alt det law x (inΩ n)
  have determinant (n : ℕ) : (actualCoordinatePull (d n) g x).det<0 := by
    change (actualCoordinatePull (actualNHDilation (a n)) g x).det<0
    rw [actualNH_same_lorentz_determinant_in_native_dilation (a n) (P n).ne']
    exact det _ (inΩ n)
  exact actualNH_same_original_electrovac_closes_from_true_metric_Faraday_component_jets
    (fun n=>actualCoordinatePull (d n) g) (fun n=>actualCoordinatePull (d n) F) G B
    Hg Hd HF determinant detG (Eventually.of_forall sol)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_same_lorentz_determinant_in_native_dilation
#print axioms EMClassification.Tod4.actualNH_same_native_scaled_physical_solution_closes_on_limit
