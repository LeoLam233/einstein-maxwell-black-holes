import TOD4_TOD5_S1_ACTUAL_THE_UNCHANGED_TRUE_NATIVE_PRODUCT_METRIC_RETAINS_BOTH_ACTUAL_PHYSICAL_SLOTS_AND_ITS_INVERSE_DERIVATIVE
import TOD4_S1_ACTUAL_SMOOTH_OBSERVER_ORIGINAL_FUTURE_NATIVE_ROOM
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.NormedSpace
import TOD4_TOD5_S1_ACTUAL_THE_FOUR_REAL_PRODUCT_COLUMNS_PAY_THE_FULL_BILINEAR_METRIC_LIPSCHITZ_BOUND_R4

namespace EMClassification.Tod4
open Set Filter Function Topology Metric ContinuousLinearMap
open scoped Manifold Topology ContDiff
noncomputable section

set_option maxHeartbeats 3000000 in
theorem actualS1_each_native_product_metric_evaluation_is_smooth_at_the_original_true_vectors
    (G : Cov2) (F : ActualS1NativeProductModel→SpaceTimeModel)
    (U : Set ActualS1NativeProductModel) (V : Set SpaceTimeModel)
    (Uo : IsOpen U) (FC : ContDiffOn ℝ ∞ F U) (FV : MapsTo F U V)
    (GC : ContDiffOn ℝ ∞ (chartB G) V) (v w : ActualS1NativeProductModel) :
    ContDiffOn ℝ ∞ (fun x=>actualS1NativeProductMetric G F x v w) U := by
  have J : ContDiffOn ℝ ∞ (fderiv ℝ F) U := FC.fderiv_of_isOpen Uo (by simp)
  have Jv : ContDiffOn ℝ ∞ (fun x=>fderiv ℝ F x v) U := J.clm_apply contDiff_const.contDiffOn
  have Jw : ContDiffOn ℝ ∞ (fun x=>fderiv ℝ F x w) U := J.clm_apply contDiff_const.contDiffOn
  have B : ContDiffOn ℝ ∞ (chartB G∘F) U := GC.comp FC FV
  exact (B.clm_apply Jv).clm_apply Jw

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 4900000 in
/-- A compact convex buffer in a real physical short product
supplies its actual metric Lipschitz price and a positive
orientation gap on the same unit cone. Both are about the
literal clock column in this very product; no artificial
observer or independent constant coefficient metric enters. -/
theorem _root_.EMClassification.ClassificationInput.actualS1_written_native_short_product_owns_its_compact_Lipschitz_metric_from_its_four_actual_column_prices
    (H : ClassificationInput (M:=M) (S:=S)) (m : M)
    (F : OpenPartialHomeomorph ActualS1NativeProductModel SpaceTimeModel)
    (U K : Set ActualS1NativeProductModel) (Uo : IsOpen U) (UF : U⊆F.source)
    (KC : IsCompact K) (Kv : Convex ℝ K) (KU : K⊆U)
    (FC : ∀ q∈U,ContDiffAt ℝ ∞ F q)
    (IC : ∀ q∈U,ContDiffAt ℝ ∞ F.symm (F q))
    (FV : MapsTo F U (extChartAt STModel m).target)
    (time : ∀ q∈U,ChartTimelike (coordTensor H.g m) (writtenTime H.timeDirection m) (F q)
      (fderiv ℝ F q (1,0))) :
    let g : (ℝ×SpaceModel)→((ℝ×SpaceModel)→L[ℝ](ℝ×SpaceModel)→L[ℝ]ℝ) :=
      actualS1NativeProductMetric (coordTensor H.g m) F
    (∃ C : NNReal,LipschitzOnWith C g K) ∧
    (∃ η>0,∀ q∈K,∀ v : ActualS1NativeProductModel,‖v‖=1→g q v v≤0→g q v (1,0)≤0→
      g q v (1,0)≤ -2*η) ∧
    (∀ q∈U,g q (1,0) (1,0)<0 ∧ ∀ v,g q (1,0) v=g q v (1,0)) ∧
    ∀ q∈U,∀ v : ActualS1NativeProductModel,v≠0→
      ((g q v v≤0∧g q v (1,0)<0) ↔
        ChartCausal (coordTensor H.g m) (writtenTime H.timeDirection m) (F q) (fderiv ℝ F q v)) := by
  intro g
  let G := coordTensor H.g m
  let V := writtenTime H.timeDirection m
  let Ω := (extChartAt STModel m).target
  let J := fderiv ℝ F
  have C : ChartCone G Ω V :=
    actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction m Subset.rfl
  have FS : ContDiffOn ℝ ∞ F U := fun q Q=>(FC q Q).contDiffWithinAt
  have GS (i j : Ix4) : ContDiffOn ℝ 1
      (fun x=>g x (actualS1NativeFourBasis i) (actualS1NativeFourBasis j)) U :=
    (actualS1_each_native_product_metric_evaluation_is_smooth_at_the_original_true_vectors
      G F U Ω Uo FS FV (actualChartB_smooth H.g H.g_smooth m)
      (actualS1NativeFourBasis i) (actualS1NativeFourBasis j)).of_le (by simp)
  have read (q u v : ActualS1NativeProductModel) : g q u v=chartB G (F q) (J q u) (J q v) := rfl
  have jI (q : ActualS1NativeProductModel) (Q : q∈U) : Injective (J q) :=
    actualS1_a_true_local_smooth_inverse_gives_injection_for_the_entire_metric_chart_derivative F q (UF Q) (FC q Q) (IC q Q)
  have vtime (q : ActualS1NativeProductModel) (Q : q∈U) : g q (1,0) (1,0)<0 := (time q Q).1
  obtain ⟨L',lip⟩ := actualS1_smooth_original_four_column_entries_give_a_compact_Lipschitz_bound_in_the_full_true_metric
    g U K Uo KC Kv KU GS
  obtain ⟨η,η₀,ηH⟩ := actualS1_one_compact_true_written_metric_pays_its_whole_unit_future_cone_against_the_literal_vertical
    K KC g lip.continuousOn G Ω V C F (fun _ Q=>FV (KU Q)) J
    (fun q Q=>jI q (KU Q)) (fun q _=>read q) (fun q Q=>vtime q (KU Q))
  refine ⟨⟨L',lip⟩,⟨η/2,half_pos η₀,?_⟩,?_,?_⟩
  · intro q Q v U C₀ T
    have B := ηH q Q v U C₀ T
    linarith only [B]
  · intro q Q
    refine ⟨vtime q Q,fun v=>?_⟩
    rw [read,read]
    exact (C.metric _ (FV Q)).2.2 _ _
  · intro q Q v nv
    let X := J q v
    let T := J q (1,0)
    have nz : X≠0 := fun E=>nv (jI q Q (E.trans (J q).map_zero.symm))
    change (chartB G (F q) X X≤0∧chartB G (F q) X T<0) ↔ ChartCausal G V (F q) X
    constructor
    · intro A
      refine ⟨A.1,?_⟩
      have ortho := C.pair_ne_zero (FV Q) nz A.1 (C.time _ (FV Q))
      by_contra! Z
      have j : 0<chartB G (F q) X (V (F q)) := lt_of_le_of_ne Z (Ne.symm ortho)
      have back : ChartCausal G V (F q) (-X) := by
        constructor
        · simpa only [map_neg,neg_apply,neg_neg] using A.1
        · simpa only [map_neg,neg_apply,neg_neg,neg_lt_zero] using j
      have Tn := C.future_pair (FV Q) back (time q Q)
      have s : 0<chartB G (F q) X T := by simpa only [map_neg,neg_apply,neg_lt_zero] using Tn
      exact s.not_gt A.2
    · intro A
      exact ⟨A.1,C.future_pair (FV Q) A (time q Q)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_each_native_product_metric_evaluation_is_smooth_at_the_original_true_vectors
#print axioms EMClassification.ClassificationInput.actualS1_written_native_short_product_owns_its_compact_Lipschitz_metric_from_its_four_actual_column_prices
