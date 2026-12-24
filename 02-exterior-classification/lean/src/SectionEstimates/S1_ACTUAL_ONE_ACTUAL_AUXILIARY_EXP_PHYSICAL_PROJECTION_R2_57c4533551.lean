import TOD4_TOD5_S1_ACTUAL_FINITE_TRUE_RETURN_ROOMS_GLUE_ONE_SMOOTH_PHYSICAL_LOG_ON_THE_ACTUAL_CLOSED_COPY_R2
import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_SMOOTH_PHYSICAL_DISPLACEMENT_HAS_ONE_AUXILIARY_EXPONENTIAL_ACROSS_ALL_FINITE_NATIVE_ROOMS_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 3400000 in
/-- The finite true local inverses of the same inward copy extend
its original return by one smooth physical projection near the
whole compact set. The extension is the true auxiliary Exp of
the physical cutoff sum of the shared actual native logarithms. -/
theorem ClassificationInput.actualS1_true_physical_log_partition_and_original_auxiliary_Exp_extend_the_same_entire_copied_return
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (O : Set M)
    (Oo : IsOpen O) (VT : ∀ x∈O,H.g x (V x) (V x)<0)
    (VS : ∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime V p) z)
    {ι : Type*} (J : Finset ι) (p : ι→M) (R : (j : ι)→ActualS1AuxiliaryLogRoom H V O (p j))
    (C : ι→Set M) (D : Set (M×M))
    (cover : ∀ w∈D,∃ j∈J,w.1∈interior (C j))
    (pair : ∀ w∈D,∀ i∈J,w.1∈C i→w∈(R i).pair)
    (equal : ∀ w∈D,∀ i∈J,∀ j∈J,w.1∈C i→w.1∈C j→(R i).vector w.1 w.2=(R j).vector w.1 w.2)
    (K T : Set M) (Kc : IsCompact K) (KT : K⊆T) (F : T→M)
    (near : ∀ x : T,(x.val,F x)∈D)
    (returns : ∀ x∈K,∃ (U : Set M) (G : M→M),IsOpen U∧x∈U ∧
      ContMDiffOn STModel STModel ∞ G U ∧ ∀ y : T,y.val∈U→G y.val=F y) :
    ∃ (Y : Set M) (π : M→M),IsOpen Y∧K⊆Y∧ContMDiffOn STModel STModel ∞ π Y ∧
      ∀ x : T,x.val∈Y→π x.val=F x := by
  obtain ⟨Q,W,Qo,KQ,WS,eq⟩ := H.actualS1_finite_true_return_charts_glue_one_physical_displacement_with_the_same_copied_side_log
    V O J p R C D cover pair equal K T Kc KT F near returns
  let e (i : ι) := extChartAt STModel (p i)
  let k (i : ι) (z : SpaceTimeModel) : GeodesicState := (z,writtenTime W (p i) z)
  let Z (i : ι) := (e i).target∩k i ⁻¹' (R i).A.domain
  have Zo (i : ι) : IsOpen (Z i) := by
    have D : ContinuousOn (k i) (e i).target := continuous_id.continuousOn.prodMk
      (fun z Z=>(WS (p i) z Z).continuousAt.continuousWithinAt)
    exact D.isOpen_inter_preimage (isOpen_extChartAt_target (p i)) (R i).A.domain_open
  let U (i : ι) := (Q∩interior (C i))∩((e i).source∩e i ⁻¹' Z i)
  have Uo (i : ι) (_ : i∈J) : IsOpen (U i) := (Qo.inter isOpen_interior).inter
    ((continuousOn_extChartAt (p i)).isOpen_inter_preimage (isOpen_extChartAt_source (p i)) (Zo i))
  have wr (i : ι) (x : M) (X : x∈(e i).source) :
      k i (e i x)=(e i x,chartForward (p i) x (W x)) := by
    change (e i x,chartForward (p i) ((e i).symm (e i x)) (W ((e i).symm (e i x))))=_
    rw [(e i).left_inv X]
  have UD (i : ι) (_ : i∈J) (x : M) (X : x∈U i) :
      x∈(e i).source ∧ (e i x,chartForward (p i) x (W x))∈(R i).A.domain := by
    refine ⟨X.2.1,?_⟩
    rw [←wr i x X.2.1]
    exact X.2.2.2
  let Y := ⋃ i∈J,U i
  have Yo : IsOpen Y := isOpen_iUnion (fun i=>isOpen_iUnion (fun I=>Uo i I))
  have KY : K⊆Y := by
    intro x X
    let z : T := ⟨x,KT X⟩
    obtain ⟨i,I,CI⟩ := cover (x,F z) (near z)
    have P := pair (x,F z) (near z) i I (interior_subset CI)
    have eX : x∈(e i).source := P.1.1
    have Rw := eq z (KQ X) i I (interior_subset CI)
    have DA : (e i x,chartForward (p i) x (W x))∈(R i).A.domain := by
      rw [Rw]
      exact ((R i).true_endpoint x (F z) P).1
    have Z' : e i x∈Z i := by
      refine ⟨(e i).map_source eX,?_⟩
      change k i (e i x)∈(R i).A.domain
      rwa [wr i x eX]
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨I,⟨KQ X,CI⟩,eX,Z'⟩⟩
  obtain ⟨π,Sπ,read⟩ := H.actualS1_finite_auxiliary_native_Exp_reads_one_smooth_physical_projection_for_the_same_vector
    V W O Oo VT VS WS J p (fun i=>actualS1AuxiliaryNativeTube (p i) O)
    U Uo (fun i=>(R i).A) (fun _ _ _ X=>X) (fun i _=>(R i).AS) UD
  refine ⟨Y,π,Yo,KY,Sπ,?_⟩
  intro x X
  obtain ⟨i,U'⟩ := mem_iUnion.mp X
  obtain ⟨I,Y'⟩ := mem_iUnion.mp U'
  have P := pair (x.val,F x) (near x) i I (interior_subset Y'.1.2)
  have E := read i I Y'
  change π x.val=(e i).symm ((R i).A.exp (e i x.val,chartForward (p i) x.val (W x.val))) at E
  rw [eq x Y'.1.1 i I (interior_subset Y'.1.2)] at E
  exact E.trans ((R i).true_endpoint x.val (F x) P).2

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_true_physical_log_partition_and_original_auxiliary_Exp_extend_the_same_entire_copied_return
