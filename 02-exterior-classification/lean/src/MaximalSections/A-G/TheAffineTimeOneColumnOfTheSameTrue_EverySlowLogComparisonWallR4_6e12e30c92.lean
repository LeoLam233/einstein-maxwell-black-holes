import C30RTod5TheActualOldEndClockKeepsItsTrueFutureTemporalApertureForEverySlowRadialWallAtEveryRealRetainedEventR2
import C30RTod5OnePhysicalFutureColumnOrientsTheWholeTrueSharpGraphWithoutTemporalStationaryTimeR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryRicci Tod3.ChartCovariance Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}

theorem c30rTod5_a_real_future_clock_and_positive_affine_time_pick_the_original_future_component_of_any_timelike_vector
    (x:M)(a:M→ℝ)(w:TVec x)(wt:H.g x w w<0)
    (temporal:∀v:TVec x,FutureCausal H.g H.timeDirection x v→
      0<actualStationaryRealTangent (mfderiv STModel RModel a x v))
    (time:0<actualStationaryRealTangent (mfderiv STModel RModel a x w)):
    FutureCausal H.g H.timeDirection x w:=by
  obtain ⟨J,g⟩:=H.lorentz x
  let t:=H.timeDirection x
  have w₁:graphMinkowskiPair (J w) (J w)<0:=(g w w).symm.trans_lt wt
  have t₁:graphMinkowskiPair (J t) (J t)<0:=(g t t).symm.trans_lt (H.timelike_direction x)
  have ne: H.g x w t≠0 := by
    rw [g]
    exact c30rTod5_written_timelike_pair_does_not_vanish (J w) (J t) w₁ t₁
  rcases lt_or_gt_of_ne ne with F|P
  · exact ⟨wt.le,F⟩
  · have Fc:FutureCausal H.g H.timeDirection x (-w):=by
      constructor
      · have a:graphMinkowskiPair (-J w) (-J w)≤0:=
          ((c30rLead14_minkowski_sign_neg_read (J w) (J w)).2.2).trans_le w₁.le
        have eq:=congrArg (fun v:SpaceTimeModel=>graphMinkowskiPair v v) (J.map_neg w)
        exact ((g (-w) (-w)).trans eq).trans_le a
      · have a:graphMinkowskiPair (-J w) (J t)<0:=
          ((c30rLead14_minkowski_sign_neg_read (J w) (J t)).1).trans_lt (neg_lt_zero.mpr (P.trans_eq (g w t)))
        have eq:=congrArg (fun v:SpaceTimeModel=>graphMinkowskiPair v (J t)) (J.map_neg w)
        exact ((g (-w) t).trans eq).trans_lt a
    have W:=temporal (-w) Fc
    have e:actualStationaryRealTangent (mfderiv STModel RModel a x (-w))=
        -actualStationaryRealTangent (mfderiv STModel RModel a x w):=by
      unfold actualStationaryRealTangent
      exact map_neg (mfderiv STModel RModel a x) w
    rw [e] at W
    exact (lt_asymm time (neg_pos.mp W)).elim

set_option maxHeartbeats 0 in
/-- In the old compact problem the affine-time-one column need not
be a spatially fixed coordinate vector. On the unmodified rim it is
nevertheless the original physical future, because its true clock
reads the original affine row. -/
theorem c30rTod5_the_actual_retained_affine_coordinate_and_its_own_timelike_column_have_the_original_future_sign
    (X:SpaceTimeModel→M)(z:SpaceTimeModel)(a:M→ℝ)
    (Xs:MDifferentiableAt STModel STModel X z)(as:MDifferentiableAt STModel RModel a (X z))
    (germ:a∘X=ᶠ[𝓝 z] (fun y=>(axisRead (0:Ix4)) y))
    (future:∀v:TVec (X z),FutureCausal H.g H.timeDirection (X z) v→
      0<actualStationaryRealTangent (mfderiv STModel RModel a (X z) v))
    (G:Cov2)(g:∀u v,chartB G z u v=H.g (X z) (mfderiv STModel STModel X z u) (mfderiv STModel STModel X z v))
    (w:SpaceTimeModel)(wt:chartB G z w w<0)(time:0<axisRead (0:Ix4) w):
    FutureCausal H.g H.timeDirection (X z) (mfderiv STModel STModel X z w):=by
  apply c30rTod5_a_real_future_clock_and_positive_affine_time_pick_the_original_future_component_of_any_timelike_vector (X z) a _
  · exact (g w w).symm.trans_lt wt
  · exact future
  · have e:=mfderiv_comp_apply z as Xs w
    rw [mfderiv_eq_fderiv] at e
    have u:actualStationaryRealTangent (mfderiv STModel RModel a (X z) (mfderiv STModel STModel X z w))=fderiv ℝ (a∘X) z w:=e.symm
    rw [u,germ.fderiv_eq,(axisRead (0:Ix4)).hasFDerivAt.fderiv]
    exact time

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_retained_affine_coordinate_and_its_own_timelike_column_have_the_original_future_sign
