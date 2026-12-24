import C30RLead14OriginalStrictPressurePriceR2
import C30RLead14OriginalCovectorSheetR2
import C30RLead14FiniteTiltPaysGeometryR2

namespace EMClassification.Tod4
open Set Filter Metric Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

/-- Once the bad-height argument has put a positive lower bound on
the actual stationary lapse, the same finite-graph normals pay every
price of the unrotated native chamber: a common slope, a positive
full-jet pressure and the sign against the same timelike test column.
Before the lapse lower bound, these are exactly the positive-vertical
bounds in the tilted chart, not bounds for the original gradient. -/
theorem c30rTod5_one_true_old_normal_book_and_a_positive_stationary_lapse_pay_the_unchanged_chart
    (G : ℕ→Cov2) (w : ℕ→SpaceModel→ℝ) (v x : SpaceModel)
    (r A B δ η : ℝ) (r0 : 0<r) (A0 : 0≤A) (B0 : 0≤B) (δ0 : 0<δ) (η0 : 0<η)
    (data : ∀ᶠ n in atTop,∀ y∈ball x r,
      DifferentiableAt ℝ (w n) y ∧
      C30RLead14OneActualOldGraphNormalPrice (G n) (w n) v y A B δ ∧
      let q := c30rLead14OldGraphEvent (w n) y
      let p := c30rLead14OldGraphSlope (w n)
      η≤ -chartB (G n) q (stationaryGraphNormalCoord (G n) p q) (eAxis 0)) :
    ∃ (L : NNReal) (m M : ℝ),0<m ∧ 0≤M ∧
      ∀ᶠ n in atTop,LipschitzOnWith L (w n) (ball x r) ∧
      ∀ y∈ball x r,
        let p := (actualGraphFullJetDisplay (w n) y).2.2
        p∈closedBall (0:SpaceModel) M ∧
        m≤actualGraphNativeFullJetPressure (G n) (actualGraphFullJetDisplay (w n) y) ∧
        0<((fun i=>c30rLead14OriginalConormal p i) ⬝ᵥ
          (fun i=>actualAxisRepack.symm (1,v) i)) := by
  let C := 48*A*B/η
  have C0 : 0≤C := by dsimp only [C]; positivity
  let L : NNReal := ⟨C,C0⟩
  let m := (1/(1+16*A*B))^2
  have mp : 0<m := by dsimp only [m]; positivity
  refine ⟨L,m,3*C,mp,by positivity,?_⟩
  filter_upwards [data] with n E
  have conv : Convex ℝ (ball x r) := convex_ball _ _
  have lap (y : SpaceModel) (Y : y∈ball x r) :
      let q := actualGraphTiltedRepackImmersion (w n) y
      let p := actualGraphVerticalPhysicalSlope (w n)
      let N := stationaryGraphNormalCoord (G n) p q
      η≤ -chartB (G n) q N (eAxis 0) := by
    dsimp only
    rw [show actualGraphTiltedRepackImmersion (w n) y=c30rLead14OldGraphEvent (w n) y from rfl,
      ←(c30rLead14_old_normal_repack_read_is_exactly_the_real_tilted_slope (G n) (w n) y).2.2]
    exact (E y Y).2.2
  have genuine (y : SpaceModel) (Y : y∈ball x r) :
      let q := actualGraphTiltedRepackImmersion (w n) y
      let p := actualGraphVerticalPhysicalSlope (w n)
      let N := stationaryGraphNormalCoord (G n) p q
      (G n q).transpose=G n q ∧ IsUnit (G n q).det ∧
      0<stationaryGraphPressure (G n) p q ∧
      (∀ i j,|G n q i j|≤A) ∧ actualGraphWrittenCoordinateBound B N := by
    dsimp only
    have P := (E y Y).2.1
    have eq := (c30rLead14_old_normal_repack_read_is_exactly_the_real_tilted_slope (G n) (w n) y).2
    rw [show actualGraphTiltedRepackImmersion (w n) y=c30rLead14OldGraphEvent (w n) y from rfl,
      ←eq.1,←eq.2]
    exact ⟨P.symm,P.det,P.pressure,P.metricPrice,P.normalPrice⟩
  have grad (y : SpaceModel) (Y : y∈ball x r) : ‖fderiv ℝ (w n) y‖≤C := by
    obtain ⟨S,D,P,A',B'⟩ := genuine y Y
    exact c30rLead14_own_signed_lapse_controls_the_true_old_spatial_derivative
      (G n) (w n) y A B η A0 B0 η0 S D P A' B' (lap y Y)
  refine ⟨?_,?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro y Y z Z
    rw [dist_eq_norm,dist_eq_norm]
    exact c30rLead14_old_true_graph_height_has_its_native_compact_slope_bound
      (G n) (w n) (ball x r) conv A B η A0 B0 η0 (fun y Y=>(E y Y).1)
      (fun b bB=>by
        obtain ⟨S,D,P,A',B'⟩ := genuine b bB
        exact ⟨S,D,P,A',B',lap b bB⟩) y Y z Z
  · intro y Y
    let p := (actualGraphFullJetDisplay (w n) y).2.2
    let q := c30rLead14OldGraphEvent (w n) y
    let S := c30rLead14OldGraphSlope (w n)
    let N := stationaryGraphNormalCoord (G n) S q
    let W := actualAxisRepack.symm (1,v)
    let P := (E y Y).2.1
    have pDef (i : Ix3) : p i=fderiv ℝ (w n) y (endUnitAxis i) := by
      exact actualGraph_same_regraph_actual_slope_in_Appendix_axis (w n) y i
    have pB : ‖p‖≤3*C := by
      calc
        ‖p‖=‖∑ i : Ix3,p i • endUnitAxis i‖ :=
          congrArg (fun b : SpaceModel=>‖b‖) (sum_smul_endUnitAxis p).symm
        _≤∑ i : Ix3,‖p i • endUnitAxis i‖ := norm_sum_le _ _
        _≤∑ _ : Ix3,C := by
          apply Finset.sum_le_sum
          intro i _
          have ei : ‖endUnitAxis i‖=1 := by
            rw [endUnitAxis_basis]
            exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one i
          rw [norm_smul,pDef,ei,mul_one]
          have G := (fderiv ℝ (w n) y).le_opNorm (endUnitAxis i)
          rw [ei,mul_one] at G
          exact G.trans (grad y Y)
        _=3*C := by simp [Finset.sum_const]
    obtain ⟨S',D',P',A',B'⟩ := genuine y Y
    have mpay := c30rLead14_compact_metric_and_true_unit_normal_pay_native_pressure
      (G n) (w n) y A B A0 B0 S' D' P' A' B'
    refine ⟨mem_closedBall.mpr (by simpa only [dist_zero_right] using pB),mpay,?_⟩
    let d := Real.sqrt (stationaryGraphPressure (G n) S q)
    have d0 : 0<d := Real.sqrt_pos.mpr P.pressure
    have F := c30rLead14_true_old_normal_pays_fixed_tilted_graph_witness_prices
      (G n) (w n) v y A B δ A0 B0 δ0 P
    have negB : δ≤ -chartB (G n) q N W := by
      have K := F.2.2.1
      change δ≤ -chartB (G n) q (actualAxisRepack.symm (actualAxisRepack N)) W at K
      rw [ContinuousLinearEquiv.symm_apply_apply] at K
      exact K
    have Bpair : chartB (G n) q N W= -(1-fderiv ℝ (w n) y v)/d := by
      unfold N
      rw [actualGraph_written_same_physical_normal_lowering (G n) S q P.symm P.det]
      have eq : S q=(fun i=>fderiv ℝ (w n) y (endUnitAxis i)) :=
        funext (c30rLead14OldGraphSlope_reads (w n) y)
      rw [eq,c30rLead14_actual_graph_conormal_coordinates_read_native_derivative]
    have cr : 0<1-fderiv ℝ (w n) y v := by
      have Q : 0< -chartB (G n) q N W := δ0.trans_le negB
      rw [Bpair,neg_div,neg_neg] at Q
      exact (div_pos_iff_of_pos_right d0).mp Q
    change 0<((fun i=>c30rLead14OriginalConormal p i) ⬝ᵥ (fun i=>W i))
    have e : (fun i=>p i)=(fun i=>fderiv ℝ (w n) y (endUnitAxis i)) := funext pDef
    rw [c30rLead14_original_conormal_is_written_componentwise,e,dotProduct]
    exact (c30rLead14_actual_graph_conormal_coordinates_read_native_derivative
      (w n) y (1,v)).symm ▸ cr

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_one_true_old_normal_book_and_a_positive_stationary_lapse_pay_the_unchanged_chart
