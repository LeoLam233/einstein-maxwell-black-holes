import TOD4_TOD5_S1_ACTUAL_SELECTED_DOUBLE_FACE_HAS_TRUE_STRICT_CONORMAL_GERM_R7_B
import TOD4_TOD5_S1_ACTUAL_ORIGINAL_CHRONOLOGY_STRATA_AND_SELECTED_EPIGRAPH
import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_ALL_CLOSURE_ATLAS_WINDOW

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- Equality of the retained within filters identifies the
closures only on an explicitly common ambient neighbourhood. -/
theorem actualS1_closures_agree_near_same_exterior_germ
    {X : Type*} [TopologicalSpace X] (p : X) {A B : Set X}
    (eq : 𝓝[A] p=𝓝[B] p) :
    ∀ᶠ q in 𝓝 p,q∈closure A↔q∈closure B := by
  have E := nhdsWithin_eq_iff_eventuallyEqSet.mp eq
  have N : ∀ᶠ q in 𝓝 p,q∈A↔q∈B := E.mono (fun _ X=>Iff.of_eq X)
  obtain ⟨U,A0,Uo,Up⟩ := _root_.mem_nhds_iff.mp N
  filter_upwards [Uo.eventually_mem Up] with q Q
  constructor
  · intro P
    apply mem_closure_iff_nhds.mpr
    intro W Wn
    obtain ⟨x,X,Y⟩ := mem_closure_iff_nhds.mp P (W∩U) (inter_mem Wn (Uo.mem_nhds Q))
    exact ⟨x,X.1,(A0 X.2).mp Y⟩
  · intro P
    apply mem_closure_iff_nhds.mpr
    intro W Wn
    obtain ⟨x,X,Y⟩ := mem_closure_iff_nhds.mp P (W∩U) (inter_mem Wn (Uo.mem_nhds Q))
    exact ⟨x,X.1,(A0 X.2).mpr Y⟩

set_option maxHeartbeats 2100000 in
/-- Any ambient double-stratum orbit near the original exterior
has only two possible closed pieces, each with a strict
spacelike conormal. This does not construct or require an
ambient curve's continuous lift to a separated label. -/
theorem ClassificationInput.actualS1_ambient_double_stratum_near_exterior_has_two_closed_strict_pieces
    (H : ClassificationInput (M:=M) (S:=S)) {p : M}
    (C : p∈closure H.outside) (P : p∈H.HplusClosed) (F : p∈H.HminusClosed) :
    ∃ A B : Set M,IsClosed A ∧ IsClosed B ∧
      ∀ᶠ q in 𝓝 p,
        (q∈closure H.outside∩(H.HplusClosed∩H.HminusClosed)→q∈A∨q∈B) ∧
        (q∈A→ActualS1StrictConormalGerm H A q) ∧
        (q∈B→ActualS1StrictConormalGerm H B q) := by
  let K := H.HplusClosed∩H.HminusClosed
  have Kc : IsClosed K := (isClosed_frontier : IsClosed H.HplusClosed).inter
    (isClosed_frontier : IsClosed H.HminusClosed)
  obtain ⟨U⟩ := H.original_exterior_actual_atlas_window_at_all_closure C
  obtain ⟨Z,Zp,Zm⟩ := U.pairing p U.center
  have piece (S : Set M) (RS : S∈originalExteriorSideLabels H.outside p) :
      ∀ᶠ q in 𝓝 p,q∈closure S∩K → ActualS1StrictConormalGerm H (closure S∩K) q := by
    by_cases Hs : p∈closure S
    · let l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside) :=
        ⟨p,𝓝[S] p,⟨S,RS,Hs,rfl⟩⟩
      obtain ⟨D,G,T,_,_,_,E,same⟩ := H.actualS1_selected_original_label_keeps_native_epigraph_side l P F
      obtain ⟨j,O,d,Oo,pO,dom,strict⟩ := D.actualS1_same_selected_double_face_has_true_strict_conormal_germ T G same
      have B := actualS1_closures_agree_near_same_exterior_germ p E
      obtain ⟨N,NN,No,Np⟩ := _root_.mem_nhds_iff.mp B
      filter_upwards [(Oo.inter No).eventually_mem (show p∈O∩N from ⟨pO,Np⟩)] with q Q _
      exact ⟨j,O∩N,d,Oo.inter No,Q,(fun _ Y=>dom Y.1),
        (fun y Y Z=>strict y Y.1 ⟨(NN Y.2).mp Z.1,Z.2⟩)⟩
    · filter_upwards [isClosed_closure.isOpen_compl.eventually_mem Hs] with q Q X
      exact (Q X.1).elim
  have cov : ∀ᶠ q in 𝓝 p,q∈closure H.outside∩K→q∈closure U.V∩K∨q∈closure U.W∩K := by
    filter_upwards [U.openU.eventually_mem U.center] with q Q X
    obtain ⟨Z,V,W⟩ := U.pairing q Q
    rcases original_corner_candidate_label_meets_one_actual_branch q H.outside Z.pos Z.neg Z.window H.outside
      X.1 Z.window_nhds Subset.rfl Z.cover with A|B
    · exact Or.inl ⟨V ▸ closure_mono inter_subset_right A,X.2⟩
    · exact Or.inr ⟨W ▸ closure_mono inter_subset_right B,X.2⟩
  refine ⟨closure U.V∩K,closure U.W∩K,isClosed_closure.inter Kc,isClosed_closure.inter Kc,?_⟩
  exact cov.and ((piece U.V ⟨Z,Or.inl Zp.symm⟩).and (piece U.W ⟨Z,Or.inr Zm.symm⟩))

end
end EMClassification
#print axioms EMClassification.actualS1_closures_agree_near_same_exterior_germ
#print axioms EMClassification.ClassificationInput.actualS1_ambient_double_stratum_near_exterior_has_two_closed_strict_pieces
