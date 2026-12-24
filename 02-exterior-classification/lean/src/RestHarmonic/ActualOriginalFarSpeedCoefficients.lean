import integration_tod3.RestActualNoInnerFarGraphSpeedData
import integration_tod3.RestActualOriginalFarMixedRow

/-! On the very same harmonic far chart of the original maximal
graph, the one asymmetric mixed row is quantitatively bounded;
combined with the true induced h this gives the native h and
stationary shift budgets for the no-inner geodesic. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford RestNewton Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem rest_mass_actual_original_graph_far_speed_coefficients
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (D : RestActualCriticalPhysicalData C τ S) (W : RestMassOriginalPhysicalGraphFar C τ) :
    ∃ R≥W.R,∀ x : SpaceModel,R<‖x‖→
      ∀ {U : Set SpaceTimeModel} (Q : RestActualOriginalMaximalFoliation U)
        (z : SpaceTimeModel),z∈U→
        restActualGraphProjection z=x→
        DifferentiableAt ℝ W.v x→
        C.metric (restActualGraphTimeShear W.v z)=C.metric (restTimeWrittenSlice τ x)→
        Q.metric z=actualCoordinatePull (restActualGraphTimeShear W.v) C.metric z→
        restMassPhysicalSpatialBlock Q.metric z=W.h x→Q.lapse z=1→
        (∀ u : SpaceModel,(1/2:ℝ)*‖u‖^2≤endMatrixPair (restMassPhysicalSpatialBlock Q.metric z) u u) ∧
          ‖restActualGraphProjection (eAxis 0-Q.normal z)‖≤12*W.wBound := by
  obtain ⟨Rc,RcW,Coe⟩ := rest_mass_original_same_far_graph_Euclidean_coercivity D W
  obtain ⟨B,B0,A⟩ := rest_actual_critical_native_state_has_common_pure_C1 D
  let R := max Rc (max (2*D.radius) (max 1 (2*B+1)))
  refine ⟨R,RcW.trans (le_max_left _ _),?_⟩
  intro x hx U Q z hz eq dv s hG hQ N1
  let r := ‖x‖
  have hr := (le_max_right _ _).trans_lt hx
  have h1 : 1<r := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hr)
  have r0 : 0<r := zero_lt_one.trans h1
  have hB : 2*B+1<r := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hr)
  have H : |C.state τ (.inl (0,0)) x|≤1/2 :=
    ((A x (max_lt ((le_max_left _ _).trans_lt hr) h1) (.inl (0,0))).1).trans
      ((div_le_iff₀ r0).mpr (by linarith only [hB]))
  have fmin : 1/2≤restMassSameWrittenF C τ x := by
    change 1/2≤1-C.state τ (.inl (0,0)) x
    linarith only [(abs_le.mp H).2]
  have f0 : 0<restMassSameWrittenF C τ x := (by norm_num : (0:ℝ)<1/2).trans_le fmin
  have fmax : |restMassSameWrittenF C τ x|≤2 := by
    rw [abs_of_pos f0]
    change 1-C.state τ (.inl (0,0)) x≤2
    linarith only [(abs_le.mp H).1]
  have K (u : SpaceModel) : (1/2:ℝ)*‖u‖^2≤endMatrixPair (restMassPhysicalSpatialBlock Q.metric z) u u := by
    rw [hQ]
    exact Coe x ((le_max_left _ _).trans_lt hx) u
  have mix (i : Ix3) : |Q.metric z 0 i.succ|≤2*W.wBound := by
    rw [hG,rest_mass_actual_original_graph_written_mixed_row C τ W.v x z eq dv s f0.ne' i,abs_mul,abs_neg]
    have p := (W.wRates x (RcW.trans_lt ((le_max_left _ _).trans_lt hx)) i).1
    have q : W.wBound/r≤W.wBound :=
      (div_le_iff₀ r0).mpr (le_mul_of_one_le_right W.wBound_nonneg h1.le)
    exact mul_le_mul fmax (p.trans q) (abs_nonneg _) (by norm_num)
  have T := rest_mass_actual_unit_lapse_written_shift_from_true_mixed_row Q z hz N1 (1/2) (2*W.wBound)
    (by norm_num) (mul_nonneg (by norm_num) W.wBound_nonneg) K mix
  exact ⟨K,T.trans_eq (by ring)⟩

#print axioms rest_mass_actual_original_graph_far_speed_coefficients
end
end EMClassification.Tod3.RestHarmonic
