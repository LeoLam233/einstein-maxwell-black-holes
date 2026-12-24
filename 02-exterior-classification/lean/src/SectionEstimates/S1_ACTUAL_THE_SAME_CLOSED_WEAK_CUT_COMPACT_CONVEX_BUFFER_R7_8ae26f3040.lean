import TOD4_TOD5_S1_ACTUAL_THE_TRUE_SMOOTH_NATIVE_PRODUCT_PAYS_ITS_OWN_METRIC_LIPSCHITZ_PRICE_AND_LITERAL_UNIT_CONE_R10
import TOD4_TOD5_S1_ACTUAL_ONE_RAW_CENTERED_TRUE_WEAK_HEIGHT_DELIVERS_A_STRUCTURED_CANONICAL_CONTACT_ROOM_WITH_ITS_EXACT_OLD_ANCHOR_R8

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Manifold Topology ContDiff
noncomputable section

variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 3500000 in
/-- Turn the inverse receipt of the same raw weak room into
metric prices on each genuine compact working buffer. The
observer in the estimate is the actual first-clock product
column, whose vector is read from the very same physical flow. -/
theorem actualS1_same_closed_weak_physical_room_supplies_its_smoothing_metric_on_each_inner_compact_buffer
    (H : ClassificationInput (M:=M) (S:=S)) (π : X→M) (V : (q : M)→TVec q)
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r) (τ : X→ℝ)
    (E P T : Set X) (D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A)))
    (e : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r A)) SpaceModel)
    (W : ActualS1ShortClosedWeakRoom U φ r A τ id D P T E)
    (W' : ActualS1WrittenPhysicalWeakRoom H π V U φ r A τ E P T D e W)
    (Inv : ∀ q∈W.J×ˢW'.Z,ContDiffAt ℝ ∞ W'.F.symm (W'.F q))
    (K : Set ActualS1NativeProductModel) (KC : IsCompact K) (Kv : Convex ℝ K)
    (KO : K⊆W.J×ˢW'.Z) :
    let g := actualS1NativeProductMetric (coordTensor H.g W'.m) W'.F
    (∃ C : NNReal,LipschitzOnWith C g K) ∧
    (∃ η>0,∀ q∈K,∀ v : ActualS1NativeProductModel,‖v‖=1→g q v v≤0→g q v (1,0)≤0→
      g q v (1,0)≤ -2*η) ∧
    (∀ q∈W.J×ˢW'.Z,g q (1,0) (1,0)<0 ∧ ∀ v,g q (1,0) v=g q v (1,0)) ∧
    ∀ q∈W.J×ˢW'.Z,∀ v : ActualS1NativeProductModel,v≠0→
      ((g q v v≤0∧g q v (1,0)<0) ↔
        ChartCausal (coordTensor H.g W'.m) (writtenTime H.timeDirection W'.m) (W'.F q) (fderiv ℝ W'.F q v)) := by
  let O := W.J×ˢW'.Z
  have OC : IsOpen O := W.Jo.prod W'.Zo
  have Fsrc : O⊆W'.F.source := fun q Q=>(W'.native q Q).1
  have FC (q : ActualS1NativeProductModel) (Q : q∈O) : ContDiffAt ℝ ∞ W'.F q := (W'.native q Q).2.1
  have FT : MapsTo W'.F O (extChartAt STModel W'.m).target := by
    intro q Q
    rw [(W'.native q Q).2.2.1]
    exact (extChartAt STModel W'.m).map_source (W'.native q Q).2.2.2.1
  have time (q : ActualS1NativeProductModel) (Q : q∈O) :
      ChartTimelike (coordTensor H.g W'.m) (writtenTime H.timeDirection W'.m) (W'.F q)
        (fderiv ℝ W'.F q (1,0)) := by
    obtain ⟨a,Aa,At⟩ := (W'.native q Q).2.2.2.2
    have j : HasDerivAt (fun t : ℝ=>(t,q.2)) (1,0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    have comp := ((FC q Q).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.1 j
    have eq : fderiv ℝ W'.F q (1,0)=a := comp.unique Aa
    rwa [eq]
  exact H.actualS1_written_native_short_product_owns_its_compact_Lipschitz_metric_from_its_four_actual_column_prices
    W'.m W'.F O K OC Fsrc KC Kv KO FC Inv FT time

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_closed_weak_physical_room_supplies_its_smoothing_metric_on_each_inner_compact_buffer
