import TOD2_FORWARD_MP_ACTUAL_PUBLIC_MATCH_DETERMINES_ROTATED_NATIVE_PAIRS_M10
import TOD2_FORWARD_MP_ACTUAL_SELECTED_ORIGINAL_CHART_SUPPLIES_OWN_SMOOTH_CLOCK_M1
import TOD2_REALIZATION_MP_ACTUAL_EUCLIDEAN_HARMONIC_FAR_JETS_R5

/-! The original end cannot be any finite puncture, even before there
is a marked (or oriented) Euclidean development: a single positive pole
keeps the physical stationary norm uniformly below its unit limit
on every bounded model ball. This uses the true H.g and the very
same time normalization as the matching chart. -/
namespace EMClassification.MPCenters
open Set Filter Function GeodesicPath Topology Metric ConverseGlue Tod3.Recovery
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
local notation "E" => SpaceTimeModel
variable {k:ℕ}
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem mp_actual_one_positive_pole_keeps_the_squared_lapse_away_from_unit_on_each_bounded_ball
    (P:MPCenters k) (i:Fin k) (B:ℝ) :
    ∃ε>0,∀z∈MPregion P,‖actualSingleCoulombSpatialProjection z‖≤B →
      ε≤|-(P.actualMPFullNativeH z^2)⁻¹+1| := by
  let p:=P.mpActualEuclideanCenter i
  let b:=max B 0+‖p‖+1
  let c:=P.mass i/b
  have b0:0<b:=by dsimp [b];positivity
  have c0:0<c:=div_pos (P.mass_pos i) b0
  have lo:0<1+c:=by linarith
  have a:1<(1+c)^2:=by nlinarith only [sq_nonneg c,c0]
  have ex:((1+c)^2)⁻¹<1:=by
    rw [←one_div,div_lt_iff₀ (sq_pos_of_pos lo),one_mul]
    exact a
  refine ⟨1-((1+c)^2)⁻¹,sub_pos.mpr ex,?_⟩
  intro z Z hB
  let x:=actualSingleCoulombSpatialProjection z
  let d:=‖x-p‖
  have ne:x≠p:=by
    intro e
    exact Z i (congrArg (fun t:SpaceModel=>WithLp.ofLp t) e)
  have d0:0<d:=norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have db:d≤b:=by
    have h:=norm_sub_le x p
    change ‖x‖≤B at hB
    dsimp [d,b]
    linarith only [h,hB,le_max_left B 0]
  have w:c≤P.mass i*d⁻¹:=by
    rw [←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (P.mass_pos i).le d0 db
  have sum:P.mass i*d⁻¹≤P.mpActualSameEuclideanHarmonicDeviation x:=
    Finset.single_le_sum (f:=fun j:Fin k=>P.mass j*‖x-P.mpActualEuclideanCenter j‖⁻¹)
      (fun j _=>mul_nonneg (P.mass_pos j).le (inv_nonneg.mpr (norm_nonneg _))) (Finset.mem_univ i)
  let U:=P.actualMPFullNativeH z
  have val:U=1+P.mpActualSameEuclideanHarmonicDeviation x:=P.mp_actual_Euclidean_label_exactly_reads_same_original_harmonic x
  have lu:1+c≤U:=by rw [val];linarith only [w.trans sum]
  have U0:0<U:=lo.trans_le lu
  have pows:(1+c)^2≤U^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr lu) (add_nonneg U0.le lo.le)]
  have inv: (U^2)⁻¹≤((1+c)^2)⁻¹:=by
    rw [←one_div,←one_div,div_le_div_iff₀ (sq_pos_of_pos U0) (sq_pos_of_pos lo),one_mul,one_mul]
    exact pows
  exact (show 1-((1+c)^2)⁻¹≤ -(U^2)⁻¹+1 by linarith only [inv]).trans (le_abs_self _)

theorem mp_actual_raw_stationary_normalization_forces_unbounded_space_in_every_matched_chart
    (H:ClassificationInput (M:=M) (S:=S)) (P:MPCenters k) (hk:0<k) (α θ:ℝ)
    (C:ChartDiffeo H.outside (MPregion P)) (m:MatchesMPInAt H P α θ C) :
    ∀B:ℝ,∃R:ℝ,∀x:SpaceModel,R<‖x‖→B<‖actualSingleCoulombSpatialProjection (C.toFun (H.selectedEnd.ι x))‖ := by
  intro B
  obtain ⟨ε,ε0,gap⟩:=P.mp_actual_one_positive_pole_keeps_the_squared_lapse_away_from_unit_on_each_bounded_ball ⟨0,hk⟩ B
  obtain ⟨R,rH,far⟩:=m.1.2 ε ε0
  refine ⟨R,?_⟩
  intro x X
  let y:=H.selectedEnd.ι x
  let q:H.FarLabel:=⟨x,rH.trans_lt X⟩
  have Y:y∈H.outside:=by
    change H.selectedEnd.ι q.val∈H.outside
    rw [←H.actualTailCut_val q]
    exact (H.actualTailCut q).val.property
  let z:=C.toFun y
  let v:=α • H.T y
  let j:=mfderiv STModel STModel C.toFun y
  have J:j v=eAxis 0:=(m.2 y Y).1
  have eq:H.g y v v = -(P.actualMPFullNativeH z^2)⁻¹:=by
    have row: H.g y v v=chartB P.actualMPFullNativeMetric z (j v) (j v):=
      ((m.2 y Y).2.1 v v).trans ((P.mp_actual_marked_public_model_on_same_original_region (C.mapsTo Y)
        (j v) (j v) (Real.cos θ) (Real.sin θ)).1)
    rw [row,J,chartB_axes]
    rfl
  have price:|H.g y v v+1|<ε:=far x X
  rw [eq] at price
  by_contra h
  exact (not_le_of_gt price) (gap z (C.mapsTo Y) (le_of_not_gt h))
end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_one_positive_pole_keeps_the_squared_lapse_away_from_unit_on_each_bounded_ball
#print axioms EMClassification.MPCenters.mp_actual_raw_stationary_normalization_forces_unbounded_space_in_every_matched_chart
