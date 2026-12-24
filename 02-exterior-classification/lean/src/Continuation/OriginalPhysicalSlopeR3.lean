import C30RLead14FiniteTiltPaysGeometryR2

namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 0 in
/-- Positive old signed lapse together with the physical weighted angle
feeds an ordinary derivative estimate in the actual unchanged
stationary chart. This is read from the same normal covector, rather
than adding an extra smallness or slope constraint to a sequence. -/
theorem c30rLead14_own_signed_lapse_controls_the_true_old_spatial_derivative
    (G : Cov2) (u : SpaceModel→ℝ) (y : SpaceModel)
    (A B η : ℝ) (A0 : 0≤A) (B0 : 0≤B) (η0 : 0<η) :
    let x := actualGraphTiltedRepackImmersion u y
    let p := actualGraphVerticalPhysicalSlope u
    let N := stationaryGraphNormalCoord G p x
    let L := -chartB G x N (eAxis 0)
    (G x).transpose=G x →
    IsUnit (G x).det →
    0<stationaryGraphPressure G p x →
    (∀ a b,|G x a b|≤A) →
    actualGraphWrittenCoordinateBound B N →
    η≤L →
    ‖fderiv ℝ u y‖≤48*A*B/η := by
  intro x p N L S D P gb nb lp
  let r := Real.sqrt (stationaryGraphPressure G p x)
  have rp : 0<r := Real.sqrt_pos.mpr P
  have id (z : ℝ×SpaceModel) :
      chartB G x N (actualAxisRepack.symm z)= -(z.1-fderiv ℝ u y z.2)/r := by
    unfold N
    rw [actualGraph_written_same_physical_normal_lowering G p x S D]
    have eq : p x=(fun i=>fderiv ℝ u y (endUnitAxis i)) :=
      c30rLead14_true_tilted_written_slope_at_the_graph u y
    rw [eq,c30rLead14_actual_graph_conormal_coordinates_read_native_derivative]
  have e0 : actualAxisRepack.symm (1,0)=eAxis 0 := by
    ext i
    obtain ⟨h₀,h₁⟩ := c30rLead14_actualAxisRepack_symm_reads_all_slots ((1:ℝ),(0:SpaceModel))
    cases i using Fin.cases with
    | zero => rw [h₀]; rfl
    | succ i => rw [h₁]; rfl
  have Lread : L=1/r := by
    unfold L
    rw [←e0,id]
    simp [neg_div]
  have L0 : 0<L := η0.trans_le lp
  let C := 16*A*B/η
  have C0 : 0≤C := by dsimp only [C]; positivity
  have row (i : Ix3) : |fderiv ℝ u y (endUnitAxis i)|≤C := by
    let W := actualAxisRepack.symm (0,endUnitAxis i)
    have ax : ‖endUnitAxis i‖=1 := by
      rw [endUnitAxis_basis]
      exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one i
    have wb : actualGraphWrittenCoordinateBound 1 W := by
      intro j
      obtain ⟨h₀,h₁⟩ := c30rLead14_actualAxisRepack_symm_reads_all_slots ((0:ℝ),endUnitAxis i)
      change |actualAxisRepack.symm (0,endUnitAxis i) j|≤1
      cases j using Fin.cases with
      | zero => rw [h₀,abs_zero]; norm_num
      | succ j =>
        rw [h₁,←ax]
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (endUnitAxis i) j
    have pay := actualGraph_observer_bilinear_coordinate_bound G x N W A B 1 A0 B0 gb nb wb
    have ew : chartB G x N W=L*fderiv ℝ u y (endUnitAxis i) := by
      unfold W
      rw [id,Lread]
      change -(0-fderiv ℝ u y (endUnitAxis i))/r=(1/r)*fderiv ℝ u y (endUnitAxis i)
      rw [zero_sub,neg_neg,div_eq_mul_inv,one_div,mul_comm]
    rw [ew,abs_mul,abs_of_pos L0,mul_one] at pay
    exact (le_div_iff₀ η0).mpr (by
      have q := (mul_le_mul_of_nonneg_right lp (abs_nonneg (fderiv ℝ u y (endUnitAxis i)))).trans pay
      simpa only [mul_comm _ η] using q)
  have norm : ‖fderiv ℝ u y‖≤3*C := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    conv_lhs => rw [←sum_smul_endUnitAxis v,map_sum]
    simp only [map_smul,smul_eq_mul,Real.norm_eq_abs]
    calc
      |∑ i : Ix3, v i*fderiv ℝ u y (endUnitAxis i)|≤
          ∑ i : Ix3, |v i*fderiv ℝ u y (endUnitAxis i)| := Finset.abs_sum_le_sum_abs _ _
      _≤∑ _ : Ix3,‖v‖*C := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i)
          (row i) (abs_nonneg _) (norm_nonneg _)
      _=3*C*‖v‖ := by simp [Finset.sum_const] <;> ring
  exact norm.trans_eq (by dsimp only [C]; ring)

set_option maxHeartbeats 0 in
/-- On the same convex core chart the old true graph heights have one
Lipschitz bound, paid by the actual compact lapse lower bound and
normal price. -/
theorem c30rLead14_old_true_graph_height_has_its_native_compact_slope_bound
    (G : Cov2) (u : SpaceModel→ℝ) (O : Set SpaceModel) (Cv : Convex ℝ O)
    (A B η : ℝ) (A0 : 0≤A) (B0 : 0≤B) (η0 : 0<η)
    (uS : ∀ y∈O,DifferentiableAt ℝ u y)
    (data : ∀ y∈O,
      let x := actualGraphTiltedRepackImmersion u y
      let p := actualGraphVerticalPhysicalSlope u
      let N := stationaryGraphNormalCoord G p x
      (G x).transpose=G x ∧ IsUnit (G x).det ∧
      0<stationaryGraphPressure G p x ∧ (∀ a b,|G x a b|≤A) ∧
      actualGraphWrittenCoordinateBound B N ∧ η≤ -chartB G x N (eAxis 0)) :
    ∀ y∈O,∀ z∈O,‖u y-u z‖≤(48*A*B/η)*‖y-z‖ := by
  have pr (y : SpaceModel) (Y : y∈O) : ‖fderiv ℝ u y‖≤48*A*B/η := by
    obtain ⟨S,D,P,metricPrice,normalPrice,L⟩ := data y Y
    exact c30rLead14_own_signed_lapse_controls_the_true_old_spatial_derivative G u y A B η A0 B0 η0 S D P metricPrice normalPrice L
  intro y Y z Z
  have pr' (y : SpaceModel) (Y : y∈O) : ‖fderiv ℝ u y-(0:SpaceModel→L[ℝ]ℝ)‖≤48*A*B/η := by
    simpa only [sub_zero] using pr y Y
  have r := Cv.norm_image_sub_le_of_norm_fderiv_le' uS pr' Z Y
  simpa using r

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_own_signed_lapse_controls_the_true_old_spatial_derivative
#print axioms EMClassification.Tod4.c30rLead14_old_true_graph_height_has_its_native_compact_slope_bound
