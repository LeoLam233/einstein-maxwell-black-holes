import TOD4_TOD5_S1_ACTUAL_THE_PHYSICAL_INVERSE_OF_ONE_REAL_PRODUCT_IS_SMOOTH_IN_THE_OTHER_ORIGINAL_LABEL_ROOM
import TOD4_TOD5_S1_ACTUAL_THE_LARGE_ORIGINAL_VISIBLE_CATALOGUE_RETAINS_THE_ACTUAL_SMOOTH_INVERSE_THROUGHOUT_EVERY_WRITTEN_PRODUCT

namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology ContDiff Manifold
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2800000 in
/-- At the common actual copied point, the source and receiving
products are compared through the genuine coordinate transition
of the original spacetime. Both inverse charts have the same
physical projection on their intersecting branches, and the
receiving product's true inverse is smooth on its actual source. -/
theorem actualS1_two_full_native_products_pay_their_own_physical_smooth_comparison_at_a_true_short_chart_overlap
    (H : ClassificationInput (M:=M) (S:=S)) (π : X→M) (τ : X→ℝ) (V : (x : M)→TVec x)
    (D : Set X) (x y : X)
    (P : ActualS1SmoothFirstCatalogueEntry H π τ V D x)
    (G' : ActualS1SmoothFirstCatalogueEntry H π τ V D y)
    (q q' : ℝ×SpaceModel) (Q : q∈P.box.F.source) (Q' : q'∈G'.box.F.source)
    (meet : P.box.F q=G'.box.F q') :
    ∃ N : OpenPartialHomeomorph X SpaceTimeModel,
      P.box.F q∈N.source∧ContDiffAt ℝ ∞ (N∘P.box.F) q∧
        ContDiffAt ℝ ∞ (G'.box.F.symm∘N.symm) (N (P.box.F q)) := by
  let z := P.box.F q
  let N := P.N.nativeChart
  let N' := G'.N.nativeChart
  let e := extChartAt STModel P.N.p
  let e' := extChartAt STModel G'.N.p
  have zP : z∈P.N.U := (P.reads q Q).2.2.2.1.1
  have zG : z∈G'.N.U := by
    change P.box.F q∈G'.N.U
    rw [meet]
    exact (G'.reads q' Q').2.2.2.1.1
  have NS : z∈N.source := P.N.mem_nativeChart zP
  have NS' : z∈N'.source := G'.N.mem_nativeChart zG
  have eP : π z∈e.source := P.N.inChart zP
  have eG : π z∈e'.source := G'.N.inChart zG
  have NtP : N z=e (π z) := P.N.nativeChart_read zP
  have NtG : N' z=e' (π z) := G'.N.nativeChart_read zG
  let J := e'∘e.symm
  have JG (w : X) (W : w∈N.source∩N'.source) : J (N w)=N' w := by
    have a : w∈P.N.A.source := W.1.1
    have b : P.N.A w∈e.source := W.1.2
    have fw : π w∈e.source := (P.N.physical a).symm ▸ b
    have fw' : N w=e (π w) := by change e (P.N.A w)=_; rw [P.N.physical a]
    change e' (e.symm (N w))=e' (G'.N.A w)
    rw [fw',e.left_inv fw,G'.N.physical W.2.1]
  have JP : ContDiffAt ℝ ∞ J (N z) := by
    have ei : ContMDiffAt 𝓘(ℝ,SpaceTimeModel) STModel ∞ e.symm (e (π z)) :=
      (contMDiffOn_extChartAt_symm P.N.p).contMDiffAt
        ((isOpen_extChartAt_target P.N.p).mem_nhds (e.map_source eP))
    have ef : ContMDiffAt STModel 𝓘(ℝ,SpaceTimeModel) ∞ e' (e.symm (e (π z))) := by
      rw [e.left_inv eP]
      exact contMDiffAt_extChartAt' (by simpa only [e',extChartAt_source] using eG)
    rw [NtP]
    exact contMDiffAt_iff_contDiffAt.mp (ef.comp (e (π z)) ei)
  have readP (w : ℝ×SpaceModel) (W : w∈P.box.F.source) : N (P.box.F w)=P.F w :=
    (P.N.nativeChart_read (P.reads w W).2.2.2.1.1).trans (P.reads w W).2.2.1.symm
  have readG (w : ℝ×SpaceModel) (W : w∈G'.box.F.source) :
      w∈G'.F.source∧G'.F w=N' (G'.box.F w) :=
    ⟨(G'.reads w W).1,(G'.reads w W).2.2.1.trans
      (G'.N.nativeChart_read (G'.reads w W).2.2.2.1.1).symm⟩
  have Gz : z∈G'.box.F.target := by
    change P.box.F q∈G'.box.F.target
    rw [meet]
    exact G'.box.F.map_source Q'
  have Gs : ContDiffAt ℝ ∞ G'.F.symm (N' z) := by
    have eQ : G'.F q'=N' z := (readG q' Q').2.trans (congrArg (fun w=>N' w) meet.symm)
    exact eQ ▸ G'.inverseSmooth q' Q'
  exact ⟨N,NS,actualS1_actual_forward_native_product_is_smooth_in_its_true_receiving_chart
    N P.box.F P.F q Q readP (P.reads q Q).2.1,
    actualS1_true_target_product_inverse_is_smooth_through_the_actual_other_physical_source_chart
      N N' G'.box.F G'.F J z ⟨⟨NS,NS'⟩,Gz⟩ JG readG JP Gs⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_two_full_native_products_pay_their_own_physical_smooth_comparison_at_a_true_short_chart_overlap
