import TOD4_TOD5_S1_ACTUAL_TWO_GENUINE_LARGER_PRODUCTS_PAY_SMOOTH_COMPARISON_THROUGH_THE_SAME_ORIGINAL_PHYSICAL_POINT_R3
import TOD4_TOD5_S1_ACTUAL_EQUAL_TRUE_SHORT_CLASSES_FORCE_THE_ACTUAL_SMOOTH_TRANSVERSE_CHANGE_AT_EVERY_OVERLAP_POINT

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
noncomputable section
variable {M X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ∞ M] [TopologicalSpace X]

/-- The genuinely large copied product and its written physical
coordinates, kept with their actual inverse on every source point.
There is no requirement that an old centre belong to a second,
smaller time rectangle. -/
structure ActualS1WrittenLargerShortProduct (π : X→M) (τ : X→ℝ) (V : (p : M)→TVec p)
    (F : OpenPartialHomeomorph (ℝ×SpaceModel) X) where
  N : ActualS1PhysicalTemporalNativeRoom π τ V
  E : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel
  physical : ∀ z∈F.source,z∈E.source∧ContDiffAt ℝ ∞ E z∧
    E z=(extChartAt STModel N.p) (π (F z))∧N.readsArc (fun t=>F (t,z.2)) z.1
  inverseSmooth : ∀ z∈F.source,ContDiffAt ℝ ∞ E.symm (E z)

set_option maxHeartbeats 3600000 in
theorem actualS1_two_raw_large_short_clock_rooms_pay_their_physical_comparison_on_the_same_copied_point
    (π : X→M) (τ : X→ℝ) (V : (p : M)→TVec p)
    {P Q : OpenPartialHomeomorph (ℝ×SpaceModel) X}
    (A : ActualS1WrittenLargerShortProduct π τ V P) (B : ActualS1WrittenLargerShortProduct π τ V Q)
    (q q' : ℝ×SpaceModel) (qP : q∈P.source) (qQ : q'∈Q.source)
    (meet : P q=Q q') :
    ∃ N : OpenPartialHomeomorph X SpaceTimeModel,
      P q∈N.source∧ContDiffAt ℝ ∞ (N∘P) q∧
        ContDiffAt ℝ ∞ (Q.symm∘N.symm) (N (P q)) := by
  let z := P q
  let N := A.N.nativeChart
  let N' := B.N.nativeChart
  let e := extChartAt STModel A.N.p
  let e' := extChartAt STModel B.N.p
  have zP : z∈A.N.U := (A.physical q qP).2.2.2.1
  have zQ : z∈B.N.U := by
    change P q∈B.N.U
    rw [meet]
    exact (B.physical q' qQ).2.2.2.1
  have NP : z∈N.source := A.N.mem_nativeChart zP
  have NQ : z∈N'.source := B.N.mem_nativeChart zQ
  have eP : π z∈e.source := A.N.inChart zP
  have eQ : π z∈e'.source := B.N.inChart zQ
  have U : N z=e (π z) := A.N.nativeChart_read zP
  have U' : N' z=e' (π z) := B.N.nativeChart_read zQ
  let J := e'∘e.symm
  have JN (w : X) (W : w∈N.source∩N'.source) : J (N w)=N' w := by
    have a : w∈A.N.A.source := W.1.1
    have b : A.N.A w∈e.source := W.1.2
    have k : π w∈e.source := (A.N.physical a).symm ▸ b
    have n : N w=e (π w) := by change e (A.N.A w)=_; rw [A.N.physical a]
    change e' (e.symm (N w))=e' (B.N.A w)
    rw [n,e.left_inv k,B.N.physical W.2.1]
  have JC : ContDiffAt ℝ ∞ J (N z) := by
    have I : ContMDiffAt 𝓘(ℝ,SpaceTimeModel) STModel ∞ e.symm (e (π z)) :=
      (contMDiffOn_extChartAt_symm A.N.p).contMDiffAt
        ((isOpen_extChartAt_target A.N.p).mem_nhds (e.map_source eP))
    have F : ContMDiffAt STModel 𝓘(ℝ,SpaceTimeModel) ∞ e' (e.symm (e (π z))) := by
      rw [e.left_inv eP]
      exact contMDiffAt_extChartAt' (by simpa only [e',extChartAt_source] using eQ)
    rw [U]
    exact contMDiffAt_iff_contDiffAt.mp (F.comp (e (π z)) I)
  have readP (w : ℝ×SpaceModel) (W : w∈P.source) : N (P w)=A.E w :=
    (A.N.nativeChart_read (A.physical w W).2.2.2.1).trans (A.physical w W).2.2.1.symm
  have readQ (w : ℝ×SpaceModel) (W : w∈Q.source) : w∈B.E.source∧B.E w=N' (Q w) :=
    ⟨(B.physical w W).1,(B.physical w W).2.2.1.trans
      (B.N.nativeChart_read (B.physical w W).2.2.2.1).symm⟩
  have Qz : z∈Q.target := by change P q∈Q.target; rw [meet]; exact Q.map_source qQ
  have inv : ContDiffAt ℝ ∞ B.E.symm (N' z) := by
    have eq : B.E q'=N' z := (readQ q' qQ).2.trans (congrArg (fun w=>N' w) meet.symm)
    exact eq ▸ B.inverseSmooth q' qQ
  exact ⟨N,NP,actualS1_actual_forward_native_product_is_smooth_in_its_true_receiving_chart
    N P A.E q qP readP (A.physical q qP).2.1,
    actualS1_true_target_product_inverse_is_smooth_through_the_actual_other_physical_source_chart
      N N' Q B.E J z ⟨⟨NP,NQ⟩,Qz⟩ JN readQ JC inv⟩

set_option maxHeartbeats 3300000 in
theorem actualS1_the_raw_written_large_products_directly_produce_smooth_short_transitions
    (π : X→M) (τ : X→ℝ) (V : (p : M)→TVec p)
    (U : Set X) (Uo : IsOpen U) (φ : ℝ×X→X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r)
    (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (P Q : ActualS1LargerProductForShortTransverseChart U φ r A τ)
    (p : ActualS1WrittenLargerShortProduct π τ V P.F)
    (q : ActualS1WrittenLargerShortProduct π τ V Q.F) :
    ContDiffOn ℝ ∞ (P.e.symm.trans Q.e) (P.e.symm.trans Q.e).source := by
  apply actualS1_actual_short_classes_produce_the_true_fixed_clock_overlap_and_every_smooth_chart_change
    U Uo φ r A τ clk P Q
  intro x y hx hy meet
  exact actualS1_two_raw_large_short_clock_rooms_pay_their_physical_comparison_on_the_same_copied_point
    π τ V p q (Q.a,x) (Q.a,y) hx hy meet

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_two_raw_large_short_clock_rooms_pay_their_physical_comparison_on_the_same_copied_point
#print axioms EMClassification.Tod4.actualS1_the_raw_written_large_products_directly_produce_smooth_short_transitions
