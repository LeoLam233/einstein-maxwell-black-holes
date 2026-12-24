import C30RTod5BothSignsOfTheOriginalOrdinaryStationaryClockTransportTheSameTrueBarrierCurvatureAlreadyOnTheActualOpenPhysicalOverlap

namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

/-- The normalized upper sign is swapped in the physically
past-oriented Gaussian writer, and the sign of the mean curvature
flips at the same time. Thus the upper and lower original graphs
keep the right strict inequalities in the old stationary time. -/
theorem c30rTod5_the_two_physical_upper_lower_barriers_pull_their_strict_actual_prices_back_to_the_old_chart_in_either_signed_time
    (G H:Cov2)(F:SpaceTimeModel→SpaceTimeModel)(z:SpaceTimeModel)
    (p q:Bool→GraphSlopeField)(φ ψ:Bool→SpaceTimeModel→ℝ)(a c:ℝ)(d:Bool→ℝ)
    (ap:0<a)(cp:c≠0)
    (O P:Set SpaceTimeModel)(Oo:IsOpen O)(Po:IsOpen P)(zP:z∈P)(Fz:F z∈O)
    (gf:∀i j,ContDiffOn ℝ ∞ (fun x=>G x i j) O)(hf:∀i j,ContDiffOn ℝ ∞ (fun x=>H x i j) P)
    (sg:∀x∈O,(G x).transpose=G x)(sh:∀x∈P,(H x).transpose=H x)
    (dg:∀x∈O,(G x).det<0)(dh:∀x∈P,(H x).det<0)
    (dp:∀ b i,DifferentiableAt ℝ (fun x=>p b x i) (F z))
    (dq:∀ b i,DifferentiableAt ℝ (fun x=>q b x i) z)
    (F₂:ContDiffAt ℝ (1+1) F z)
    (clock:∀b,ψ b=ᶠ[𝓝 z]fun w=>c*φ b (F w)+d b)
    (same:∀b,∀ᶠ w in 𝓝 z,
      w∈P ∧ F w∈O ∧
      (∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,L.toContinuousLinearMap=fderiv ℝ F w) ∧
      DifferentiableAt ℝ F w ∧ DifferentiableAt ℝ (φ b) (F w) ∧ DifferentiableAt ℝ (ψ b) w ∧
      (∀u v,chartB G (F w) (fderiv ℝ F w u) (fderiv ℝ F w v)=a^2*chartB H w u v) ∧
      graphActualClockCovector (φ b) (F w)=actualFillingTimeGraphConormal (p b (F w)) ∧
      graphActualClockCovector (ψ b) w=actualFillingTimeGraphConormal (q b w) ∧
      0<stationaryGraphPressure H (q b) w)
    (law:let k(b:Bool):ℝ:=chartVectorDivergence H (stationaryGraphNormalCoord H (q b)) z
      (0<c→k true<0 ∧ 0<k false)∧(c<0→0<k true ∧ k false<0)):
    0<stationaryGraphPressure G (p true) (F z) ∧
    0<stationaryGraphPressure G (p false) (F z) ∧
    chartVectorDivergence G (stationaryGraphNormalCoord G (p true)) (F z)<0 ∧
    0<chartVectorDivergence G (stationaryGraphNormalCoord G (p false)) (F z):=by
  have k(b:Bool):=c30rTod5_the_same_actual_old_barrier_curvature_on_two_open_rooms_keeps_the_exact_native_clock_orientation
    G H F z (p b) (q b) (φ b) (ψ b) a c (d b) ap cp O P Oo Po zP Fz
    gf hf sg sh dg dh (dp b) (dq b) F₂ (clock b) (same b)
  refine ⟨(k true).1,(k false).1,?_,?_⟩
  · rcases lt_or_gt_of_ne cp with past|future
    · have m:= (law.2 past).1
      change 0<chartVectorDivergence H (stationaryGraphNormalCoord H (q true)) z at m
      rw [show chartVectorDivergence H (stationaryGraphNormalCoord H (q true)) z = _ from (k true).2] at m
      rcases mul_pos_iff.mp m with alt|alt
      · exact (not_lt_of_ge (mul_neg_of_pos_of_neg ap (div_neg_of_neg_of_pos past (abs_pos.mpr cp))).le alt.1).elim
      · exact alt.2
    · have m:= (law.1 future).1
      change chartVectorDivergence H (stationaryGraphNormalCoord H (q true)) z<0 at m
      rw [show chartVectorDivergence H (stationaryGraphNormalCoord H (q true)) z = _ from (k true).2] at m
      rcases mul_neg_iff.mp m with alt|alt
      · exact alt.2
      · exact (not_lt_of_ge (mul_nonneg ap.le (div_nonneg future.le (abs_nonneg _))) alt.1).elim
  · rcases lt_or_gt_of_ne cp with past|future
    · have m:= (law.2 past).2
      change chartVectorDivergence H (stationaryGraphNormalCoord H (q false)) z<0 at m
      rw [show chartVectorDivergence H (stationaryGraphNormalCoord H (q false)) z = _ from (k false).2] at m
      rcases mul_neg_iff.mp m with p|p
      · exact (not_lt_of_ge (mul_neg_of_pos_of_neg ap (div_neg_of_neg_of_pos past (abs_pos.mpr cp))).le p.1).elim
      · exact p.2
    · have m:= (law.1 future).2
      change 0<chartVectorDivergence H (stationaryGraphNormalCoord H (q false)) z at m
      rw [show chartVectorDivergence H (stationaryGraphNormalCoord H (q false)) z = _ from (k false).2] at m
      rcases mul_pos_iff.mp m with alt|alt
      · exact alt.2
      · exact (not_lt_of_ge (mul_nonneg ap.le (div_nonneg future.le (abs_nonneg _))) alt.1).elim

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_two_physical_upper_lower_barriers_pull_their_strict_actual_prices_back_to_the_old_chart_in_either_signed_time
