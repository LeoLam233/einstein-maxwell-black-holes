import C30RTod5TheActualHarmonicLogMetricKeepsEveryTrueFirstAndSecondWordWithOneUniformBufferBudget
import C30RTod5TheVerySamePhysicalHarmonicMetricHasOneJointTrueCartesianCtwoErrorOnEveryLateCenteredBuffer
import C30RTod5OneActualCompactLogRatioRoomGivesEveryNearbyOriginalHarmonicMetricAUniformStrictClockAndWeightReserveR4
import C30RTod5OneLiteralHarmonicLogComparisonRectangleAndItsWholePhysicalGraphStayInsideTheSameCartesianReceivingBuffer

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ

variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S][ChartedSpace E M][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The actual sixteen harmonic ADM metric slots supply one
strict, uniformly controlled comparison clock on every late
shifted and scaled original outer room. This goes from the real
Cartesian rates through the actual log-coordinate derivatives;
neither the second metric jets nor the observer's pressure is
a separate hypothesis. -/
theorem c30rTod5_the_same_original_harmonic_ADM_metric_pays_the_complete_actual_weighted_log_wall_reserve_on_every_sufficiently_far_real_center
    (H:ClassificationInput (M:=M) (S:=S))(τ:ℝ)(N:RestActualOriginalPhysicalEndReceipt H τ):
    let K:=c30rTod5ClosedRectangularPhysicalComparisonBox 2 18 18
    let W:=c30rTod5HarmonicComparisonOpenSpacetimeBox
    let φ:=c30rTod5TrueRectangularLogWallClock (1/4) (1/4) ((1:ℝ)+1)
    ∃S≥1,∃a b C L:ℝ,0≤a∧0≤b∧0≤C∧0<L ∧
      ∀q:V,S<‖q‖→
      let B:=fun y:V=>N.A.toPhysicalChart.metric (restTimeWrittenSlice τ (actualGraphOuterDilation q (‖q‖/128) y))
      let G:=c30rTod5HarmonicLogWrittenMetric B
      (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) W) ∧
      (∀z∈W,(G z).transpose=G z) ∧
      ∀z∈K,(G z).det<0 ∧ G z 0 0<0 ∧ C30RLead14OriginalWeightedReserve G φ z a b C L:=by
  intro K W φ
  have h0:=c30rTod5_the_true_old_harmonic_log_box_sits_inside_the_actual_cartesian_buffer_and_receives_its_same_small_height_graph
    (fun _:V=>(0:ℝ)) (fun _ _=>by norm_num)
  dsimp only at h0
  have Kc:IsCompact K:=h0.1
  have kr:∀z∈K,0<axisRead 1 z:=h0.2.1
  let O:=ball (0:V) 64
  have Oo:IsOpen O:=isOpen_ball
  have into:MapsTo c30rTod5HarmonicLogSpatialReceiver K O:=h0.2.2.1
  have inc:W⊆K:=h0.2.2.2.2.2.1
  obtain ⟨S,S1,A,A0,old⟩:=c30rTod5_the_same_true_ADM_receipt_pays_one_joint_Ctwo_metric_error_before_any_logarithmic_or_graph_rechart H τ N
  obtain ⟨M,M1,jets⟩:=
    c30rTod5_the_true_harmonic_log_Gram_transports_all_native_first_and_second_cartesian_slot_budgets_on_one_fixed_buffer K Kc kr
  obtain ⟨η,ηp,a,b,C,L,a0,b0,c0,L0,reserve⟩:=
    c30rTod5_the_same_fixed_harmonic_log_wall_clock_has_a_uniform_open_pressure_and_weighted_reserve_for_the_actual_far_metric
      1 zero_le_one K Kc kr
  let R:=max S (M*A/η+1)
  let D:=M*(A+1)
  have M0:0≤M:=zero_le_one.trans M1
  have D0:0≤D:=by dsimp [D];positivity
  refine ⟨R,S1.trans (le_max_left _ _),max a D,b,C,L,le_max_of_le_left a0,b0,c0,L0,?_⟩
  intro q Q B G
  have qS:S<‖q‖:=(le_max_left _ _).trans_lt Q
  have q1:1<‖q‖:=S1.trans_lt qS
  have qp:0<‖q‖:=zero_lt_one.trans q1
  let E₀:=c30rTod5ActualOldHarmonicFarSlotError H τ N q
  have oldData:=old q qS
  have Es(i j:Ix4):ContDiffOn ℝ ∞ (fun y=>E₀ y i j) O:=oldData.2.1 i j
  have coeff(i j:Ix4):(fun y=>B y i j)=(fun y=>E₀ y i j+originalRestFlatMetric i j):=by
    funext y
    change B y i j=(B y i j-originalRestFlatMetric i j)+originalRestFlatMetric i j
    exact (sub_add_cancel _ _).symm
  have Bs(i j:Ix4):ContDiffOn ℝ ∞ (fun y=>B y i j) O:=by
    rw [coeff i j]
    exact (Es i j).add contDiffOn_const
  have flat1(i j:Ix4):|originalRestFlatMetric i j|≤1:=by
    fin_cases i <;> fin_cases j <;> norm_num [originalRestFlatMetric,Matrix.diagonal_apply]
  have first(i j:Ix4)(u:Ix3):
      EqOn (graphDir (endUnitAxis u) (fun y=>B y i j))
        (graphDir (endUnitAxis u) (fun y=>E₀ y i j)) O:=by
    intro x X
    have D':DifferentiableAt ℝ (fun y=>E₀ y i j) x:=((Es i j).contDiffAt (Oo.mem_nhds X)).differentiableAt (by simp)
    change fderiv ℝ (fun y=>B y i j) x (endUnitAxis u)=_
    rw [coeff i j,(D'.hasFDerivAt.add_const (originalRestFlatMetric i j)).fderiv]
    rfl
  have second(i j:Ix4)(u v:Ix3):
      EqOn (graphDir (endUnitAxis v) (graphDir (endUnitAxis u) (fun y=>B y i j)))
        (graphDir (endUnitAxis v) (graphDir (endUnitAxis u) (fun y=>E₀ y i j))) O:=by
    intro x X
    have D':graphDir (endUnitAxis u) (fun y=>B y i j)=ᶠ[𝓝 x]
        graphDir (endUnitAxis u) (fun y=>E₀ y i j):=(Oo.eventually_mem X).mono (fun y Y=>first i j u Y)
    change fderiv ℝ _ x (endUnitAxis v)=fderiv ℝ _ x (endUnitAxis v)
    rw [D'.fderiv_eq]
  have Al:A/‖q‖≤A:=by
    calc
      _≤A/1:=div_le_div_of_nonneg_left A0 zero_lt_one q1.le
      _=_:=div_one _
  have rawBound(z:E)(Z:z∈K)(i j:Ix4):
      let y:=c30rTod5HarmonicLogSpatialReceiver z
      let f:=fun x:V=>B x i j
      |f y|≤A+1 ∧ (∀u:Ix3,|graphDir (endUnitAxis u) f y|≤A+1) ∧
        ∀u v:Ix3,|graphDir (endUnitAxis v) (graphDir (endUnitAxis u) f) y|≤A+1:=by
    intro y f
    have Y:y∈O:=into Z
    have P:=oldData.2.2 y Y i j
    refine ⟨?_,?_ ,?_⟩
    · change |B y i j|≤A+1
      rw [congrFun (coeff i j) y]
      exact (abs_add_le _ _).trans (add_le_add (P.1.trans Al) (flat1 i j))
    · intro u
      change |graphDir (endUnitAxis u) (fun x=>B x i j) y|≤_
      rw [first i j u Y]
      exact (P.2.1 u).trans (Al.trans (le_add_of_nonneg_right zero_le_one))
    · intro u v
      change |graphDir (endUnitAxis v) (graphDir (endUnitAxis u) (fun x=>B x i j)) y|≤_
      rw [second i j u v Y]
      exact (P.2.2 u v).trans (Al.trans (le_add_of_nonneg_right zero_le_one))
  have actual:=jets B O Oo (A+1) (by positivity) Bs into rawBound
  have err:=jets E₀ O Oo (A/‖q‖) (div_nonneg A0 qp.le) Es into
    (fun z Z i j=>oldData.2.2 _ (into Z) i j)
  have flat(z:E):c30rTod5HarmonicLogWrittenMetric (fun _=>originalRestFlatMetric) z=c30rTod5FlatHarmonicLogRatioMetric z:=by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [c30rTod5HarmonicLogWrittenMetric,c30rTod5HarmonicLogWrittenEntryFactor,c30rTod5HarmonicLogAxisFactor,
        c30rTod5FlatHarmonicLogRatioMetric,originalRestFlatMetric,Matrix.diagonal_apply] <;> ring
  have close(z:E)(Z:z∈K)(i j:Ix4):|G z i j-c30rTod5FlatHarmonicLogRatioMetric z i j|≤η:=by
    have eq:G z i j-c30rTod5FlatHarmonicLogRatioMetric z i j=c30rTod5HarmonicLogWrittenMetric E₀ z i j:=by
      rw [←flat z]
      change c30rTod5HarmonicLogWrittenEntryFactor i j z*B _ i j-
        c30rTod5HarmonicLogWrittenEntryFactor i j z*originalRestFlatMetric i j=
        c30rTod5HarmonicLogWrittenEntryFactor i j z*(B _ i j-originalRestFlatMetric i j)
      ring
    rw [eq]
    apply (err z Z i j).1.trans
    have grow:M*A/η+1<‖q‖:=(le_max_right _ _).trans_lt Q
    rw [←mul_div_assoc]
    apply (div_le_iff₀ qp).mpr
    have e:= (div_le_iff₀ ηp).mp (show M*A/η≤‖q‖ from by linarith only [grow])
    exact e.trans_eq (mul_comm _ _)
  have gS(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>G z i j) W:=by
    have s1:W⊆{z:E|0<axisRead 1 z}:=fun z Z=>kr z (inc Z)
    have ζs:ContDiffOn ℝ ∞ c30rTod5HarmonicLogSpatialReceiver {z:E|0<axisRead 1 z}:=
      (c30rTod5_the_true_harmonic_log_receiver_has_the_original_three_Cartesian_legs_and_keeps_the_exact_four_dimensional_shape
        (eAxis 1) (by simp [axisRead,eAxis])).2.1
    exact ((c30rTod5_the_actual_harmonic_log_column_factors_and_their_metric_entry_products_are_smooth_at_all_positive_ratios.2 i j).mono s1).mul
      ((Bs i j).comp (ζs.mono s1) (fun z Z=>into (inc Z)))
  have sym(z:E)(_ :z∈W):(G z).transpose=G z:=by
    ext i j
    change c30rTod5HarmonicLogWrittenEntryFactor j i z*B _ j i=
      c30rTod5HarmonicLogWrittenEntryFactor i j z*B _ i j
    rw [show B (c30rTod5HarmonicLogSpatialReceiver z) j i=B (c30rTod5HarmonicLogSpatialReceiver z) i j from
      congrArg (fun D:Mat=>D i j) (N.A.toPhysicalChart.symmetric _)]
    unfold c30rTod5HarmonicLogWrittenEntryFactor
    ring
  exact ⟨gS,sym,reserve G D D0 close
    (fun z Z i v j=>(actual z Z i j).2.1 v)
    (fun z Z i w v j=>(actual z Z i j).2.2 v w)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_harmonic_ADM_metric_pays_the_complete_actual_weighted_log_wall_reserve_on_every_sufficiently_far_real_center
