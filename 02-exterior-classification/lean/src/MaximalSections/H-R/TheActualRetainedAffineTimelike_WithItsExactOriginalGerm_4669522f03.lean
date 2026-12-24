import C30RTod5EverySlowFixedLogarithmicRimObserverHasItsExactPhysicalPressureOnTheUnchangedRoomOfTheSameMatchedClockR2
import C30RTod5TheAffineTimeOneColumnOfTheSameTrueRetainedOriginalRoomReallyIsFutureForEverySlowLogComparisonWallR4
import C30RSeatHorizontalFullConormal

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryRicci Tod3.StationaryTransform Tod3.ChartCovariance Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

set_option maxHeartbeats 0 in
/-- The comparison-clock sign needed by the old compact graph
is on its actual (possibly tilted) time-one field. It follows
from the original temporal clock and the identity of the
actual ambient metric and comparison scalar in the same
retained physical chart. No stationary-vector time condition
is used. -/
theorem c30rTod5_the_true_log_rim_comparison_clock_pays_actual_positive_pressure_and_the_future_time_one_column_in_every_unchanged_registered_solver_germ
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (T:M→ℝ)(read:∀q:H.actualOutsideOpen,N.product.symm q=(T q.val,H.actualOrbitProjection q))
    (Tsm:ContMDiffOn STModel RModel ∞ T H.outside)
    (Tfuture:∀x∈H.outside,∀v:TVec x,FutureCausal H.g H.timeDirection x v→
      0<actualStationaryRealTangent (mfderiv STModel RModel T x v))
    (U:Set (C30RBase H))(Uo:IsOpen U)(depth:C30RBase H→ℝ)
    (E:C30RTod5ActualDeepEndClock adm U depth)
    (matched:∀x∈c30rTod5ActualPhysicalSaturation adm U,T x=E.t x):
    ∃c>0,c≤1/2 ∧ ∀(h:ℝ→ℝ),ContDiff ℝ ∞ h→(∀v,|deriv h v|≤c)→
      ∀d:ℝ,∀p:C30RBase H,
        letI:=H.actualOrbitChartedSpace
        let e:=extChartAt CutModel p
        let V:={z:SpaceTimeModel|c30rInsideSource H p z ∧ e.symm (actualAxisRepack z).2∈U}
        let G:=c30rGSharpFromOriginal N Qe p 1
        let θ:=c30rTod5TrueComparisonClock (h∘depth∘e.symm) d
        ∀(z:SpaceTimeModel),z∈V→∀(D:Cov2)(a:SpaceTimeModel→ℝ)(w:SpaceTimeModel),
          D z=G z→a=ᶠ[𝓝 z]θ→chartB D z w w<0→0<axisRead (0:Ix4) w→
          0<graphActualClockSquare D a z ∧ 0<fderiv ℝ a z w:=by
  letI:=H.actualOrbitChartedSpace
  obtain ⟨c,cp,cB,states⟩:=
    c30rTod5_every_sufficiently_slow_actual_logarithmic_wall_is_a_regular_positive_pressure_clock_in_each_same_retained_original_room
      adm N Qe T read U Uo depth E matched
  refine ⟨c,cp,cB,?_⟩
  intro h hs hB d p e V G θ z Z D a w same ag tw t₁
  have P:=(states h hs hB d).2.2 p
  let X:=c30rSourceRoom N p
  have xt:X z∈H.outside:=(N.product ((actualAxisRepack z).1,e.symm (actualAxisRepack z).2)).property
  have xS:MDifferentiableAt STModel STModel X z:=(c30rSourceRoomSmooth N p z Z.1).mdifferentiableAt (by simp)
  have tS:MDifferentiableAt STModel RModel T (X z):=
    (Tsm.contMDiffAt (H.actualOutside_isOpen.mem_nhds xt)).mdifferentiableAt (by simp)
  have tr:T∘X=ᶠ[𝓝 z](fun y=>axisRead (0:Ix4) y):=
    Eventually.of_forall (c30rTod5_the_same_matched_original_product_reads_its_own_true_affine_time_in_each_unchanged_four_dimensional_room N T read p)
  have Gp(v₁ v₂:SpaceTimeModel):chartB D z v₁ v₂=chartB G z v₁ v₂:=by
    rw [chartB_eval,chartB_eval,same]
  have phys(v₁ v₂:SpaceTimeModel):chartB D z v₁ v₂=
      H.g (X z) (mfderiv STModel STModel X z v₁) (mfderiv STModel STModel X z v₂):=by
    rw [Gp]
    have j:=c30rTrueSharpChartAllTangentRead N Qe p 1 z Z.1 v₁ v₂
    rw [c30rSharpIdentityAtOriginalParameter] at j
    exact j
  have fw:=c30rTod5_the_actual_retained_affine_coordinate_and_its_own_timelike_column_have_the_original_future_sign
    (H:=H) X z T xS tS tr (Tfuture (X z) xt) D phys w tw t₁
  have Q:0<graphActualClockSquare G θ z:=(P.2.2.2.2.1 z Z).2.2
  refine ⟨?_,?_⟩
  · unfold graphActualClockSquare graphActualClockGradient graphActualClockCovector chartPartial at *
    rwa [same,ag.fderiv_eq]
  · rw [ag.fderiv_eq]
    exact P.2.2.2.2.2 z Z w fw

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_log_rim_comparison_clock_pays_actual_positive_pressure_and_the_future_time_one_column_in_every_unchanged_registered_solver_germ
