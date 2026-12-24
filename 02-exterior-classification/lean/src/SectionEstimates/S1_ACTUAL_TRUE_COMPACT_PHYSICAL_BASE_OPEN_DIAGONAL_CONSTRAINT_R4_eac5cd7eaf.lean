import TOD4_TOD5_S1_ACTUAL_TWO_TRUE_PHYSICAL_AUXILIARY_LOG_ROOMS_SHARE_AN_OPEN_PAIR_REGION_OF_EQUAL_DISPLACEMENTS_R3
import TOD4_TOD5_S1_ACTUAL_ALL_FINITE_ACTIVE_AUXILIARY_LOG_DIAGONAL_AND_TRANSITION_ROOMS_SHARE_ONE_OPEN_PHYSICAL_PAIR_CONSTRAINT_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 3200000 in
/-- The original compact physical footprint supplies a finite true
auxiliary-log cover and one near-diagonal open condition chosen
before any actual inward snapshot. At a pair satisfying it, all
active local logs are defined, give one physical tangent, and
one of their true open bases contains the copied point. -/
theorem ClassificationInput.actualS1_compact_actual_footprint_constructs_finite_native_log_cover_and_one_open_pair_condition
    (H : ClassificationInput (M:=M) (S:=S)) (V : (y : M)→TVec y)
    (O : Set M) (Oo : IsOpen O) (KT : ∀ x∈O,H.g x (V x) (V x)<0)
    (VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
    (K : Set M) (Kc : IsCompact K) (KO : K⊆O) :
    ∃ (J : Finset K) (R : (i : K)→ActualS1AuxiliaryLogRoom H V O i.val) (C : K→Set M) (W : Set (M×M)),
      IsOpen W ∧ (∀ x∈K,(x,x)∈W) ∧
      (∀ i∈J,IsCompact (C i)∧IsClosed (C i)∧C i⊆(R i).base) ∧
      (∀ w∈W,∃ i∈J,w.1∈interior (C i)) ∧
      (∀ w∈W,∀ i∈J,w.1∈C i→w∈(R i).pair) ∧
      ∀ w∈W,∀ i∈J,∀ j∈J,w.1∈C i→w.1∈C j→(R i).vector w.1 w.2=(R j).vector w.1 w.2 := by
  classical
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace SpaceTimeModel M
  let R (i : K) := Classical.choice
    (H.actualS1_original_auxiliary_observer_produces_a_true_near_diagonal_native_log_room V O Oo KT VS i.val (KO i.property))
  have self (i : K) : i.val∈(R i).base := ⟨mem_extChartAt_source _,(R i).center⟩
  choose C Cc CD CB using fun i : K=>exists_compact_subset (R i).base_open (self i)
  let B (i : K) := interior (C i)
  have cov : K⊆⋃ i : K,B i := by
    intro x X
    let i : K := ⟨x,X⟩
    exact mem_iUnion.mpr ⟨i,CD i⟩
  obtain ⟨J,KJ⟩ := Kc.elim_finite_subcover B (fun _=>isOpen_interior) cov
  have pairs (ij : K×K) :=
    H.actualS1_two_original_native_log_rooms_have_one_open_physical_pair_overlap_with_equal_vectors
      V O Oo KT VS ij.1.val ij.2.val (R ij.1) (R ij.2)
  choose P Po PD PR PE using pairs
  let Q (ij : K×K) := C ij.1∩C ij.2
  obtain ⟨U,Uo,UK,UR⟩ := actualS1_finite_closed_active_log_conditions_have_one_open_physical_pair_room
    (J.product J) K Q (fun ij _=>(Cc ij.1).isClosed.inter (Cc ij.2).isClosed) P (fun ij _=>Po ij)
    (fun ij _ x X=>PD ij x ⟨CB ij.1 X.2.1,CB ij.2 X.2.2⟩)
  let N := ⋃ i∈J,B i
  have No : IsOpen N := isOpen_iUnion (fun i=>isOpen_iUnion (fun _=>isOpen_interior))
  let W := U∩Prod.fst ⁻¹' N
  refine ⟨J,R,C,W,Uo.inter (No.preimage continuous_fst),
    fun x X=>⟨UK x X,KJ X⟩,fun i _=>⟨Cc i,(Cc i).isClosed,CB i⟩,?_,?_,?_⟩
  · intro w W'
    obtain ⟨i,E⟩ := mem_iUnion.mp W'.2
    obtain ⟨I,X⟩ := mem_iUnion.mp E
    exact ⟨i,I,X⟩
  · intro w W' i I X
    have T := UR w.1 w.2 W'.1 (i,i) (Finset.mem_product.mpr ⟨I,I⟩) ⟨X,X⟩
    exact (PR (i,i) T).1
  · intro w W' i I j J' X Y
    exact PE (i,j) w (UR w.1 w.2 W'.1 (i,j) (Finset.mem_product.mpr ⟨I,J'⟩) ⟨X,Y⟩)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_compact_actual_footprint_constructs_finite_native_log_cover_and_one_open_pair_condition
