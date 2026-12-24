import TOD4_TOD5_S1_ACTUAL_RAW_PHYSICAL_AUXILIARY_GEOMETRY_PRODUCES_ITS_OWN_SMOOTH_NEAR_DIAGONAL_LOG_ROOMS
import TOD4_TOD5_S1_ACTUAL_TRUE_AUXILIARY_LOG_ROOMS_AGREE_AS_PHYSICAL_TANGENTS_NEAR_EVERY_COMMON_ZERO_PAIR_R5

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2300000 in
/-- Auxiliary logarithms from two true original native rooms
have one common open physical pair constraint at every point
of their shared zero section. Each admissible pair returns the
same actual tangent movement in both rooms. -/
theorem ClassificationInput.actualS1_two_original_native_log_rooms_have_one_open_physical_pair_overlap_with_equal_vectors
    (H : ClassificationInput (M:=M) (S:=S)) (V : (y : M)→TVec y)
    (O : Set M) (Oo : IsOpen O) (KT : ∀ x∈O,H.g x (V x) (V x)<0)
    (VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
    (p q : M) (A : ActualS1AuxiliaryLogRoom H V O p) (B : ActualS1AuxiliaryLogRoom H V O q) :
    ∃ U : Set (M×M),IsOpen U ∧ (∀ x∈A.base∩B.base,(x,x)∈U) ∧
      U⊆A.pair∩B.pair ∧ ∀ w∈U,A.vector w.1 w.2=B.vector w.1 w.2 := by
  let D : Set (M×M) := {w | w∈A.pair∩B.pair ∧ A.vector w.1 w.2=B.vector w.1 w.2}
  let U := interior D
  refine ⟨U,isOpen_interior,?_,fun _ W=>(interior_subset W).1,fun _ W=>(interior_subset W).2⟩
  intro x X
  let e := extChartAt STModel p
  let f := extChartAt STModel q
  let r := H.rechart p q
  let P (w : M×M) : GeodesicState := (e w.1,e w.2)
  have src : x∈e.source := X.1.1
  have tar : x∈f.source := X.2.1
  have ec : ContinuousAt e x :=
    (continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds src)
  have P₁ : ContinuousAt (e∘(Prod.fst : M×M→M)) (x,x) := by
    apply ContinuousAt.comp
    · exact ec
    · exact continuous_fst.continuousAt
  have P₂ : ContinuousAt (e∘(Prod.snd : M×M→M)) (x,x) := by
    apply ContinuousAt.comp
    · exact ec
    · exact continuous_snd.continuousAt
  have PC : ContinuousAt P (x,x) := P₁.prodMk P₂
  have α := A.zero _ X.1.2
  have β := B.zero _ X.2.2
  have AD : (e x,0)∈A.A.domain := α.2 ▸ (A.read _ α.1).1.2
  have BD : (f x,0)∈B.A.domain := β.2 ▸ (B.read _ β.1).1.2
  have N := H.actualS1_near_a_common_physical_zero_pair_native_log_rooms_choose_one_true_tangent V O Oo KT VS
    p q x src tar A.A B.A (fun _ Z=>Z) (fun _ Z=>Z) A.E B.E A.er B.er
    (A.WT α.1) (B.WT β.1) α.2 β.2 AD BD
  apply mem_interior_iff_mem_nhds.mpr
  have n : ∀ᶠ w in 𝓝 (x,x),
      chartBackward p (e.symm (P w).1) (A.E.symm (P w)).2 =
      chartBackward q (e.symm (P w).1) (B.E.symm (r (P w).1,r (P w).2)).2 :=
    PC.tendsto.eventually N
  filter_upwards [(A.pair_open.inter B.pair_open).eventually_mem ⟨A.diag x X.1,B.diag x X.2⟩,n] with w W E
  refine ⟨W,?_⟩
  change chartBackward p (e.symm (e w.1)) (A.E.symm (e w.1,e w.2)).2 =
    chartBackward q (e.symm (e w.1)) (B.E.symm (r (e w.1),r (e w.2))).2 at E
  have R₁ : r (e w.1)=f w.1 := H.rechart_val W.1.1.1 q
  have R₂ : r (e w.2)=f w.2 := H.rechart_val W.1.1.2 q
  rw [e.left_inv W.1.1.1,R₁,R₂] at E
  exact E

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_two_original_native_log_rooms_have_one_open_physical_pair_overlap_with_equal_vectors
