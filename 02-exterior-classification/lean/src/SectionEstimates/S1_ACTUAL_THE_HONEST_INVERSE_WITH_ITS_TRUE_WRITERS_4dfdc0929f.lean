import TOD4_TOD5_S1_ACTUAL_THE_SAME_RAW_COMPACT_GAMMA_HAS_ONE_SMOOTH_ATLAS_AND_TRUE_INVERSES_FOR_EVERY_WORKING_ROOM
import TOD4_TOD5_S1_ACTUAL_THE_SMOOTH_OPEN_SHORT_BASE_HAS_EXACTLY_ITS_OWN_PHYSICAL_WORKING_ATLAS_R2
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_COMPACT_TRANSVERSE_BASE_PAYS_A_FINITE_SMOOTH_SUBORDINATE_PARTITION_ON_AN_OPEN_BUFFER_R3

namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 6800000 in
/-- On the open span of the exact charts used to write the
actual weak section, a smooth partition is subordinate to
those same physical working rooms. Each active chart is in
the true atlas, receives the same old height/readback, and
supports its smooth weight on an open buffer rather than
only at a formal centre point. -/
theorem ActualS1RawCompactGraphWithItsOwnSmoothInverseCatalogue.actual_same_compact_weak_graph_and_its_real_inverse_catalogue_pay_one_subordinate_partition_with_true_writers
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val} {C : Set (ActualS1OriginalLabel H)}
    (B : ActualS1RawCompactGraphWithItsOwnSmoothInverseCatalogue H x sides C) :
    let G := B.data.core
    let T := actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T
    let p : G.U→Quotient T := Quotient.mk T
    let P := G.π∘(Subtype.val : G.Q→M)
    let E := (Subtype.val : G.Q→M) ⁻¹' G.D₀
    let D := p '' (Subtype.val ⁻¹' E)
    let Past := P ⁻¹' ((Subtype.val : H.outside→M) '' sides.past)
    let Fut := P ⁻¹' ((Subtype.val : H.outside→M) '' sides.future)
    let Y := G.W∩closure D
    Y.Nonempty →
    ∃ O : Set (Quotient T),IsOpen O ∧
      ∃ K : Set O,IsCompact K∧(Subtype.val : O→Quotient T) '' K=Y ∧
      ∃ A : ChartedSpace SpaceModel O,letI := A
        IsManifold CutModel ∞ O ∧
        ∃ (J : Finset K) (N : Set O) (χ : K→O→ℝ),IsOpen N∧K⊆N∧
          (∀ z∈N,(∀ i∈J,0≤χ i z)∧∑ i∈J,χ i z=1)∧
          ∀ i∈J,ContMDiffOn CutModel RModel ∞ (χ i) N∧
            ∃ (e : OpenPartialHomeomorph (Quotient T) SpaceModel)
              (f : OpenPartialHomeomorph O SpaceModel)
              (W : ActualS1ShortClosedWeakRoom G.U G.φ G.r G.T B.data.τ id D Past Fut E)
              (V : Set (Quotient T)),IsOpen V∧i.val.val∈V∧V⊆W.O∧W.O⊆e.source∧
                f∈A.atlas∧f.source=Subtype.val ⁻¹' e.source∧
                (∀ z : O,f z=e z.val)∧tsupport (χ i)⊆Subtype.val ⁻¹' V ∧
                (∃ R : ActualS1WrittenPhysicalWeakRoom H P G.V G.U G.φ G.r G.T B.data.τ E Past Fut D e W,
                  ∀ z∈W.J×ˢR.Z,ContDiffAt ℝ ∞ R.F.symm (R.F z))∧
                ∀ y : Y,y.val∈V→G.Γ y=W.γ y.val := by
  classical
  intro G T p P E D Past Fut Y YN
  let _ : T2Space (Quotient T) := G.baseT2
  obtain ⟨e,trans,rooms⟩ := B.atlas
  let O : Set (Quotient T) := ⋃ i,(e i).source
  have Ysub : Y⊆O := by
    intro y Yy
    obtain ⟨j,W,V,Vo,yV,VW,WE,physical,agrees⟩ := rooms ⟨y,Yy⟩
    exact mem_iUnion.mpr ⟨j,WE (VW yV)⟩
  obtain ⟨y,yY⟩ := YN
  have ON : O.Nonempty := ⟨y,Ysub yY⟩
  obtain ⟨f,Oo,SC,F,A,AM,LC,AT⟩ :=
    actualS1_the_true_open_short_span_has_a_smooth_manifold_structure_with_exactly_its_original_physical_atlas
      p G.quo e O rfl ON trans
  let _ : SecondCountableTopology O := SC
  let _ : ChartedSpace SpaceModel O := A
  let _ : IsManifold CutModel ∞ O := AM
  let K : Set O := Subtype.val ⁻¹' Y
  have KY : (Subtype.val : O→Quotient T) '' K=Y := by
    ext z
    constructor
    · rintro ⟨q,Q,rfl⟩; exact Q
    · intro Z; exact ⟨⟨z,Ysub Z⟩,Z,rfl⟩
  have Yc : IsCompact Y := G.Wc.inter_right isClosed_closure
  have Kc : IsCompact K := by rw [Subtype.isCompact_iff,KY]; exact Yc
  let η : K→Y := fun k=>⟨k.val.val,k.property⟩
  choose j W V Vo center VW WE physical agrees using (fun k : K=>rooms (η k))
  let Z : K→Set O := fun k=>(Subtype.val : O→Quotient T) ⁻¹' V k
  have Zo (k : K) : IsOpen (Z k) := (Vo k).preimage continuous_subtype_val
  have mem (k : K) : k.val∈Z k := center k
  obtain ⟨J,N,χ,No,KN,props,norm⟩ :=
    actualS1_true_compact_transverse_base_constructs_one_finite_smooth_supported_partition_on_an_open_buffer K Kc Z Zo mem
  refine ⟨O,Oo,K,Kc,KY,A,AM,J,N,χ,No,KN,norm,?_⟩
  intro k kJ
  have atF : f (j k)∈A.atlas := AT.symm ▸ mem_range_self (j k)
  exact ⟨(props k kJ).1,e (j k),f (j k),W k,V k,Vo k,center k,VW k,WE k,atF,
    (F (j k)).1,(F (j k)).2,(props k kJ).2,physical k,agrees k⟩

end
end EMClassification
#print axioms EMClassification.ActualS1RawCompactGraphWithItsOwnSmoothInverseCatalogue.actual_same_compact_weak_graph_and_its_real_inverse_catalogue_pay_one_subordinate_partition_with_true_writers
