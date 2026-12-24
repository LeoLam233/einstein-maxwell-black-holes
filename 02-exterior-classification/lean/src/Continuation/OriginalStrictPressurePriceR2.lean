import C30RLead14OriginalPhysicalSlopeR3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

theorem c30rLead14_original_vertical_lapse_reads_reciprocal_true_pressure
    (G : Cov2) (u : SpaceModel→ℝ) (y : SpaceModel) :
    let x := actualGraphTiltedRepackImmersion u y
    let p := actualGraphVerticalPhysicalSlope u
    let N := stationaryGraphNormalCoord G p x
    (G x).transpose=G x → IsUnit (G x).det →
    -chartB G x N (eAxis 0)=1/Real.sqrt (stationaryGraphPressure G p x) := by
  intro x p N S D
  have id (z : ℝ×SpaceModel) :
      chartB G x N (actualAxisRepack.symm z)=
        -(z.1-fderiv ℝ u y z.2)/Real.sqrt (stationaryGraphPressure G p x) := by
    unfold N
    rw [actualGraph_written_same_physical_normal_lowering G p x S D]
    have eq : p x=(fun i=>fderiv ℝ u y (endUnitAxis i)) :=
      c30rLead14_true_tilted_written_slope_at_the_graph u y
    rw [eq,c30rLead14_actual_graph_conormal_coordinates_read_native_derivative]
  have e0 : actualAxisRepack.symm (1,0)=eAxis 0 := by
    ext i
    obtain ⟨a,b⟩ := c30rLead14_actualAxisRepack_symm_reads_all_slots ((1:ℝ),(0:SpaceModel))
    cases i using Fin.cases with
    | zero => rw [a]; rfl
    | succ i => rw [b]; rfl
  rw [←e0,id]
  simp [neg_div]

/-- The genuine old normal price pays a positive pressure margin in
the same old stationary coordinates. No additional ellipsoid or
elliptic coefficient is required. -/
theorem c30rLead14_compact_metric_and_true_unit_normal_pay_native_pressure
    (G : Cov2) (u : SpaceModel→ℝ) (y : SpaceModel)
    (A B : ℝ) (A₀ : 0≤A) (B₀ : 0≤B) :
    let x := actualGraphTiltedRepackImmersion u y
    let p := actualGraphVerticalPhysicalSlope u
    let N := stationaryGraphNormalCoord G p x
    (G x).transpose=G x → IsUnit (G x).det →
    0<stationaryGraphPressure G p x →
    (∀ i j,|G x i j|≤A) → actualGraphWrittenCoordinateBound B N →
    (1/(1+16*A*B))^2≤actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay u y) := by
  intro x p N S D P M U
  let r := Real.sqrt (stationaryGraphPressure G p x)
  have r₀ : 0<r := Real.sqrt_pos.mpr P
  have O : actualGraphWrittenCoordinateBound 1 (eAxis (0:Ix4)) := by
    intro j
    change |(if j=(0:Ix4) then (1:ℝ) else 0)|≤1
    split <;> simp
  have L := actualGraph_observer_bilinear_coordinate_bound G x N
    (eAxis 0) A B 1 A₀ B₀ M U O
  have id := c30rLead14_original_vertical_lapse_reads_reciprocal_true_pressure G u y S D
  change -chartB G x N (eAxis 0)=1/r at id
  have R : 1/r≤16*A*B := by
    rw [←id]
    have b := (neg_le_abs (chartB G x N (eAxis 0))).trans L
    simpa only [mul_one] using b
  have C : 0<1+16*A*B := by positivity
  have Er : 1/(1+16*A*B)≤r := (div_le_iff₀ C).2 (by
    have q := (div_le_iff₀ r₀).1 R
    linarith only [q,r₀])
  have E := pow_le_pow_left₀ (by positivity : 0≤1/(1+16*A*B)) Er 2
  have Pr : actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay u y)=
      stationaryGraphPressure G p x := by
    unfold actualGraphNativeFullJetPressure
    rfl
  rw [Pr,←Real.sq_sqrt P.le]
  exact E

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_compact_metric_and_true_unit_normal_pay_native_pressure
