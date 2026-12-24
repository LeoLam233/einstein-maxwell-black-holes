import TOD4_TOD5_S1_ACTUAL_COMPACT_TRUE_SIGNED_VERTICAL_FLOW_RETAINS_ONE_ORIGINAL_ODE_ROOM_ON_EACH_WHOLE_SHORT_ORBIT
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_SHORT_VERTICAL_MOTION_PRODUCES_ONE_OPEN_HAUSDORFF_BASE_AND_EMBEDS_THE_ORIGINAL_COMPACT_CUT_R4
import TOD4_TOD5_S1_ACTUAL_ORIGINAL_CUT_CLOSURE_INSIDE_THE_CLOSED_EXTERIOR_HAS_NO_CHRONOLOGICAL_PAIR_EVEN_AT_EQUAL_PROJECTIONS

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X ι : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 3400000 in
/-- C30R's actual first temporal atlas constructs the original
compact cut's open Hausdorff short vertical quotient. It
provides both the genuine labelled motion and its no-return
radius, and the compact original labelled set embeds into the
base. No global action or hypothetical enlarged manifold is
needed. -/
theorem ClassificationInput.actualS1_original_first_temporal_atlas_keeps_the_full_joint_true_vertical_and_every_shorter_Hausdorff_base
    (H : ClassificationInput (M:=M) (S:=S))
    (π : X→M) (πC : Continuous π) (τ : X→ℝ) (V : (y : M)→TVec y)
    (K : Set X) (Kc : IsCompact K)
    (old : ∀ x∈K,π x∈closure (range H.cut.inclusion))
    (phys : ∀ x∈K,π x∈closure H.outside)
    (A : ι→OpenPartialHomeomorph X M) (p : ι→M) (D : ι→Set X)
    (Do : ∀ i,IsOpen (D i)) (cov : K⊆⋃ i,D i)
    (AS : ∀ i,D i⊆(A i).source) (read : ∀ i,EqOn π (A i) (A i).source)
    (src : ∀ i,MapsTo π (D i) (extChartAt STModel (p i)).source)
    (τS : ∀ i,ContMDiffOn STModel 𝓘(ℝ,ℝ) ∞ (τ∘(A i).symm) (A i '' D i))
    (VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
    (future : ∀ i,∀ x∈D i,FutureTimelike H.g H.timeDirection (π x) (V (π x)))
    (margin : ∀ i,∀ x∈D i,∀ u : SpaceTimeModel,
      let e := extChartAt STModel (p i)
      let z := e (π x)
      let a := H.actualS1AuxiliaryWrittenMetric V (p i)
      let g := coordTensor H.g (p i)
      chartB a z u u=1→chartB g z u u≤0→chartB g z u (writtenTime V (p i) z)≤0→
      (1/2:ℝ)≤fderiv ℝ (τ∘(A i).symm∘e.symm) z u) :
    ∃ (B : Set X) (b : ℝ) (Φ : X×ℝ→X),
      IsOpen B ∧ K⊆B ∧ 0<b ∧ ContinuousOn Φ (B×ˢIcc (-b) b) ∧
      (∀ x∈B,Φ (x,0)=x) ∧ ActualS1RestartVerticalGerm B b Φ ∧
      (∀ x∈B,∃ N : ActualS1PhysicalTemporalNativeRoom π τ V,
        ∀ t∈Ioo (-b) b,N.readsArc (fun s=>Φ (x,s)) t) ∧
      (∀ x∈B,∀ t∈Icc (-b) b,τ (Φ (x,t))=τ x+t ∧
        (t<0→Chronological H.g H.timeDirection (π (Φ (x,t))) (π x))∧
        (0<t→Chronological H.g H.timeDirection (π x) (π (Φ (x,t))))) ∧
      ∀ δ>0,∃ (U : Set X) (r : ℝ) (KU : K⊆U),
      let φ := fun x : ℝ×X=>Φ (x.2,x.1)
      ∃ A' : ActualS1ShortLocalFlowData U φ r,
        let S' := actualS1ShortLocalFlowSetoid U φ r A'
        let P : U→Quotient S' := Quotient.mk S'
        IsOpen U ∧ IsOpenQuotientMap P ∧ T2Space (Quotient S') ∧
        Topology.IsClosedEmbedding (fun x : K=>P ⟨x.val,KU x.property⟩) ∧
        U⊆B ∧ 0<r ∧ r≤δ ∧ 3*r≤b ∧ ContinuousOn Φ (U×ˢIcc (-r) r) ∧
        (∀ x∈U,∃ N : ActualS1PhysicalTemporalNativeRoom π τ V,∀ t∈Icc (-r) r,N.readsArc (fun s=>Φ (x,s)) t) ∧
        ∀ x∈U,∀ t∈Icc (-r) r,τ (Φ (x,t))=τ x+t := by
  classical
  have roomAt (x : K) := by
    let i := Classical.choose (mem_iUnion.mp (cov x.property))
    have X : x.val∈D i := Classical.choose_spec (mem_iUnion.mp (cov x.property))
    exact H.actualS1_one_original_temporal_window_pays_the_entire_local_native_vertical_room
      π τ V (A i) (p i) (D i) (Do i) (AS i) (read i) (src i) (τS i) VS (future i) x.val X (margin i)
  choose N U d φ W using roomAt
  have openU (i : K) : IsOpen (U i) := (W i).1
  have KU : K⊆⋃ i,U i := fun x X=>mem_iUnion.mpr ⟨⟨x,X⟩,(W ⟨x,X⟩).2.1⟩
  obtain ⟨B,b,Φ,Bo,KB,b0,BC,zero,native,reads,run⟩ :=
    H.actualS1_its_genuine_native_vertical_rooms_retain_one_original_native_room_on_every_short_trajectory
      π πC τ V K Kc N U openU KU d (fun i=>(W i).2.2.2.2.1) φ
      (fun i=>(W i).2.2.2.2.2.1) (fun i=>(W i).2.2.2.2.2.2.1) (fun i=>(W i).2.2.2.2.2.2.2)
  refine ⟨B,b,Φ,Bo,KB,b0,BC,zero,native,?_,run,?_⟩
  · intro x X
    obtain ⟨i,I⟩ := reads x X
    exact ⟨N i,I⟩
  intro δ δ₀
  let r := min (b/4) δ
  have r0 : 0<r := lt_min (div_pos b0 (by norm_num)) δ₀
  have rδ : r≤δ := min_le_right _ _
  have R : 3*r≤b := by
    have B : r≤b/4 := min_le_left _ _
    linarith only [B,b0]
  have rb : r<b := by linarith only [r0,R]
  have short : Icc (-r) r⊆Ioo (-b) b :=
    fun _ t=>⟨(neg_lt_neg rb).trans_le t.1,t.2.trans_lt rb⟩
  have ach (x : X) (hx : x∈K) (y : X) (hy : y∈K) : ¬Chronological H.g H.timeDirection (π x) (π y) :=
    H.actualS1_original_closed_cut_is_achronal_also_for_equal_ambient_projections (π x) (π y) (old x hx) (old y hy) (phys x hx)
  obtain ⟨W',O',KW,WB,A',Pm,T,J⟩ :=
    actualS1_true_signed_vertical_and_original_achronal_cut_produce_their_actual_short_base K B Kc Bo KB π
      (Chronological H.g H.timeDirection) ach b r r0 R Φ BC zero native
      (fun x X t T'=>(run x X t T').2.1) (fun x X t T'=>(run x X t T').2.2)
  refine ⟨W',r,KW,A',O',Pm,T,J,WB,r0,rδ,R,BC.mono ?_,?_,?_⟩
  · intro q Q
    exact ⟨WB Q.1,Ioo_subset_Icc_self (short Q.2)⟩
  · intro x X
    obtain ⟨i,I⟩ := reads x (WB X)
    exact ⟨N i,fun t T'=>I t (short T')⟩
  · exact fun x X t T'=>(run x (WB X) t (Ioo_subset_Icc_self (short T'))).1

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_first_temporal_atlas_keeps_the_full_joint_true_vertical_and_every_shorter_Hausdorff_base
