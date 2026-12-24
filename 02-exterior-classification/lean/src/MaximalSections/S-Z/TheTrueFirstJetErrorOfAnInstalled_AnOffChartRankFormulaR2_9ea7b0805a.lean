import C30RTod5TheActualExtremeShoulderWithItsOneTrueAngularGermSuppliesTheFullMeasuredDifferentiableActiveTensorAtEveryParameter
import C30RSeatEndsEveryGenuinePowerReceiverOfTheSameActualFilledEndGivesTheOldPhysicalSolverItsTwoTrueCurvatureSignsForTheOneUnroundedEvenProfileOnTheSameOrbitBook

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod4 Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel

/-- A uniform measured first-jet error from the actual canonical
extreme model is all the installed graph needs. Its inverse square
root powers have a strict curvature margin proportional to the square
root of the original radius; an order-radius metric error leaves half
that margin in both signs. The ambient field entering is the actual
nonlinear switch pullback or its genuine retained field. -/
theorem c30rTod5_the_same_measured_extreme_first_jet_price_pays_its_two_original_inverse_square_root_comparisons_at_every_actual_late_point
    (G₀:ℝ→Cov2)(U:Set E)(J:Set C30RTod5BarrierFirstJet)(jc:IsCompact J)
    (jo:J⊆c30rTod5BarrierFirstJetDomain)(B a₀ m:ℝ)(bp:0≤B)(ap:0<a₀)(mp:0<m)
    (mdl:let sl:=fun (a:ℝ)(w:E)(i:Ix3)=>if i=0 then c30rTod5DegenerateScaledPowerSlope 1 (1/2) a (w 1) else 0
      ∀s∈Icc (0:ℝ) 1,∀z∈U,∀a∈Icc (0:ℝ) a₀,
      (G₀ s z).transpose=G₀ s z ∧ DifferentiableAt ℝ (G₀ s) z ∧
      (∀h∈Icc (-a) a,DifferentiableAt ℝ (sl h) z ∧ c30rTod5NativeBarrierFirstJetOf (G₀ s) (sl h) z∈J) ∧
      chartVectorDivergence (G₀ s) (stationaryGraphNormalCoord (G₀ s) (sl a)) z≤ -m*a ∧
      m*a≤chartVectorDivergence (G₀ s) (stationaryGraphNormalCoord (G₀ s) (sl (-a))) z):
    ∃η>0,∀ε∈Ioo (0:ℝ) η,∀s∈Icc (0:ℝ) 1,∀z∈U,∀G:Cov2,
      DifferentiableAt ℝ G z→(G z).transpose=G z→
      ‖actualPhysicalFullMetricJet G z-actualPhysicalFullMetricJet (G₀ s) z‖≤B*ε→
      (G z).det<0 ∧ ActualMaterialPowerSignsAt G ε 1 (1/2) (m/2) true z:=by
  obtain ⟨δ,dp,changeMean⟩:=the_actual_signed_inner_comparison_barriers_keep_their_true_pressure_and_mean_curvature_under_the_same_uniform_metric_jet_error_at_arbitrary_events_of_different_installed_late_cuts
    J jc jo (1-(1/2:ℝ)) m B (by norm_num) (by norm_num) mp bp
  have pAt:ContinuousAt (fun e:ℝ=>e^(1-(1/2:ℝ))) 0:=
    Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))
  have zsmall:(0:ℝ)^(1-(1/2:ℝ))<a₀:=by rwa [Real.zero_rpow (by norm_num : 1-(1/2:ℝ)≠0)]
  obtain ⟨r,rp,small⟩:=Metric.eventually_nhds_iff.mp (pAt.eventually (gt_mem_nhds zsmall))
  refine ⟨min δ r,lt_min dp rp,?_⟩
  intro ε ep s ss z zs G gd gs close
  let a:=ε^(1-(1/2:ℝ))
  let sl:=fun (a:ℝ)(w:E)(i:Ix3)=>if i=0 then c30rTod5DegenerateScaledPowerSlope 1 (1/2) a (w 1) else 0
  have dε:ε∈Ioo (0:ℝ) δ:=⟨ep.1,ep.2.trans_le (min_le_left _ _)⟩
  have e0:dist ε 0<r:=by
    rw [Real.dist_eq,sub_zero,abs_of_pos ep.1]
    exact ep.2.trans_le (min_le_right _ _)
  have amp:a∈Icc (0:ℝ) a₀:=⟨(Real.rpow_pos_of_pos ep.1 _).le,(small e0).le⟩
  obtain ⟨mSym,mDiff,slopes,minus,plus⟩:=mdl s ss z zs a amp
  have pa:=slopes a ⟨neg_le_self amp.1,le_rfl⟩
  have ma:=slopes (-a) ⟨le_rfl,neg_le_self amp.1⟩
  have down:=changeMean ε dε G (G₀ s) (sl a) z gd mDiff pa.1 gs mSym pa.2 close
  have ups:=changeMean ε dε G (G₀ s) (sl (-a)) z gd mDiff ma.1 gs mSym ma.2 close
  refine ⟨down.1,?_⟩
  unfold ActualMaterialPowerSignsAt
  simp only [if_true]
  exact ⟨down.2.1,ups.2.1,by simpa only [neg_mul, a, sl] using down.2.2.1 minus,ups.2.2.2 plus⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_same_measured_extreme_first_jet_price_pays_its_two_original_inverse_square_root_comparisons_at_every_actual_late_point
