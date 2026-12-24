import C30RSeatSpin.OriginalPhysicalTheSameSignedStationaryClockGivesTheVerySameAbsoluteNativeAngleAndPaysTheOtherActualReferenceClock

/-! Use the time orientation of the actual finite material chamber.
The physical time axis itself is timelike; the two unit observers
are in its same hand by their own pairings. The measured upper
angle estimate is therefore its true positive normalized angle. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem c30rTod2_the_same_true_finite_material_time_axis_orients_its_actual_graph_normal_and_pays_the_positive_measured_clock_angle
    (G : Cov2) (z n : E) (L : E≃L[ℝ]E)
    (sym : (G z).transpose=G z)
    (read : ∀ u v,chartB G z u v=graphMinkowskiPair (L u) (L v))
    (inv : IsUnit (G z).det)
    (p : 0<graphActualClockSquare G (axisRead 0) z)
    (time : chartB G z (eAxis 0) (eAxis 0)<0)
    (unit : chartB G z n n= -1) (hand : chartB G z n (eAxis 0)<0)
    (m : ℝ) (price : -chartB G z n (graphActualTemporalObserver G (axisRead 0) z)≤m) :
    -chartB G z n (graphActualTemporalObserver G (axisRead 0) z)∈Ioc 0 m := by
  let g := chartB G z
  let e : E := eAxis 0
  let a := -g e e
  let W := (Real.sqrt a)⁻¹ • e
  let V := graphActualTemporalObserver G (axisRead 0) z
  have ap : 0<a := neg_pos.mpr time
  have PA : 0<(Real.sqrt a)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr ap)
  have symm (u v : E) : g u v=g v u :=
    c30rLead14_written_symm_of_same_matrix G z u v
      (fun i j=>(congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A i j) sym).symm)
  have WU : g W W= -1 := calc
    _=(Real.sqrt a)⁻¹^2*g e e := by
      unfold W
      simp only [map_smul,_root_.smul_apply,smul_eq_mul]
      ring
    _=a⁻¹*(-a) := by rw [inv_pow,Real.sq_sqrt ap.le]; simp [a]
    _= -1 := by rw [mul_neg,inv_mul_cancel₀ ap.ne']
  have Wn : 0< -g n W := by
    change 0< -g n ((Real.sqrt a)⁻¹ • e)
    rw [map_smul,smul_eq_mul]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg PA hand)
  have VU : g V V= -1 := actualGraph_temporalObserver_unit _ _ _ inv p
  have dt : fderiv ℝ (axisRead 0 : E→ℝ) z e=1 := by
    rw [(axisRead 0).hasFDerivAt.fderiv]
    simp [e,axisRead,eAxis]
  have v₀ : g e V<0 := by
    change g e (-(graphActualClockSquare G (axisRead 0) z)^(-(1/2):ℝ) •
      graphActualClockGradient G (axisRead 0) z)<0
    rw [map_smul,smul_eq_mul,show g e (graphActualClockGradient G (axisRead 0) z)=
      fderiv ℝ (axisRead 0 : E→ℝ) z e from actualGraph_clockGradient_written G (axisRead 0) z inv e,
      dt,mul_one]
    exact neg_neg_of_pos (Real.rpow_pos_of_pos p _)
  have Wv : 0< -g V W := by
    change 0< -g V ((Real.sqrt a)⁻¹ • e)
    rw [map_smul,smul_eq_mul,symm V e]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg PA v₀)
  exact ⟨zero_lt_one.trans_le (c30rTod5_the_same_original_unit_graph_normal_transfers_its_native_rim_angle_to_the_fixed_future_observer
    G z n W V sym L read unit WU VU Wn Wv).1,price⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_true_finite_material_time_axis_orients_its_actual_graph_normal_and_pays_the_positive_measured_clock_angle
