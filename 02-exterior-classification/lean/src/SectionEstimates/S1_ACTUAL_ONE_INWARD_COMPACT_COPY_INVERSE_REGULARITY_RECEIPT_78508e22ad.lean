import TOD4_S1_ACTUAL_TEMPORAL_VERTICAL_TRUE_SMOOTH_ROOM_R5

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {L M : Type*} [TopologicalSpace L] [TopologicalSpace M]

/-- The image of the genuinely open labelled original interior is
open in the copied physical manifold and is dense at every point
copied from the interior of the compact carrier. Any certified
physical chart property, including smoothness of both directions,
is preserved. On ambient open boxes the one labelled return map has the actual signed inverse-flow
representatives. This applies even at labels with identical projected
events: the restriction of the box is taken on the embedded copy. -/
theorem actualS1_same_compact_copy_preserves_the_local_return_chart_regularity_receipt
    (π : L→M) (I K : Set L) (dense : Dense I)
    (originalOpen : ∀ Q : Set L,IsOpen Q→IsOpen (π '' (Q∩I)))
    (i : K→M) (ic : IsEmbedding i) (regular : OpenPartialHomeomorph M M→Prop)
    (rooms : ∀ x : K,x.val∈interior K→
      ∃ (N : Set L) (E : OpenPartialHomeomorph M M),
        IsOpen N∧x.val∈N∧regular E∧
        ∀ y : K,y.val∈N→π y.val∈E.source∧E (π y.val)=i y) :
    ∃ (U : Set M) (F : range i→M),
      IsOpen U ∧ U=i '' (Subtype.val ⁻¹' (interior K∩I)) ∧
      (∀ x : K,F ⟨i x,mem_range_self x⟩=π x.val) ∧
      ∀ x : K,x.val∈interior K→
        i x∈closure U ∧ ∃ (V : Set M) (E : OpenPartialHomeomorph M M),
          IsOpen V∧i x∈V∧V⊆E.target∧regular E∧
          ∀ y : range i,y.val∈V→F y=E.symm y.val := by
  classical
  let U := i '' (Subtype.val ⁻¹' (interior K∩I))
  let F : range i→M := fun y=>π (Classical.choose y.property : K).val
  have read (x : K) : F ⟨i x,mem_range_self x⟩=π x.val := by
    have E : i (Classical.choose (mem_range_self x : i x∈range i))=i x :=
      Classical.choose_spec (mem_range_self x : i x∈range i)
    exact congrArg (fun y : K=>π y.val) (ic.injective E)
  have Uo : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,⟨X,Z⟩,rfl⟩
    obtain ⟨N,E,No,xN,_,V⟩ := rooms x X
    let Q := interior K∩N
    let P := π '' (Q∩I)
    have Po : IsOpen P := originalOpen Q (isOpen_interior.inter No)
    have PE : P⊆E.source := by
      rintro _ ⟨y,Y,rfl⟩
      exact (V ⟨y,interior_subset Y.1.1⟩ Y.1.2).1
    have P' : E '' P⊆U := by
      rintro _ ⟨_,⟨y,Y,rfl⟩,rfl⟩
      exact ⟨⟨y,interior_subset Y.1.1⟩,⟨Y.1.1,Y.2⟩,(V ⟨y,interior_subset Y.1.1⟩ Y.1.2).2.symm⟩
    have xE : i x∈E '' P := ⟨π x.val,⟨x.val,⟨⟨X,xN⟩,Z⟩,rfl⟩,(V x xN).2⟩
    exact mem_of_superset ((E.isOpen_image_of_subset_source Po PE).mem_nhds xE) P'
  refine ⟨U,F,Uo,rfl,read,fun x X=>⟨?_,?_⟩⟩
  · apply mem_closure_iff_nhds.mpr
    intro A AN
    have PN : i ⁻¹' A∈𝓝 x := ic.continuous.continuousAt.tendsto AN
    rw [nhds_subtype_eq_comap] at PN
    obtain ⟨P,PN,PA⟩ := mem_comap.mp PN
    obtain ⟨z,ZA,ZI⟩ := mem_closure_iff_nhds.mp (dense x.val) (P∩interior K)
      (inter_mem PN (isOpen_interior.mem_nhds X))
    let y : K := ⟨z,interior_subset ZA.2⟩
    exact ⟨i y,PA (show y.val∈P from ZA.1),y,⟨ZA.2,ZI⟩,rfl⟩
  · obtain ⟨N,E,No,xN,ES,V⟩ := rooms x X
    have No' : IsOpen (Subtype.val ⁻¹' N : Set K) := No.preimage continuous_subtype_val
    obtain ⟨A,Ao,NA⟩ := ic.isInducing.isOpen_iff.mp No'
    have XA : i x∈A := by
      have J : x∈(Subtype.val ⁻¹' N : Set K) := xN
      rw [←NA] at J
      exact J
    have XT : i x∈E.target := by
      rw [←(V x xN).2]
      exact E.map_source (V x xN).1
    let W := A∩E.target
    refine ⟨W,E,Ao.inter E.open_target,⟨XA,XT⟩,inter_subset_right,ES,?_⟩
    rintro ⟨_,y,rfl⟩ Y
    have NY : y.val∈N := by
      have Y' : y∈i ⁻¹' A := Y.1
      rw [NA] at Y'
      exact Y'
    change F ⟨i y,mem_range_self y⟩=E.symm (i y)
    rw [read y,←(V y NY).2,E.left_inv (V y NY).1]

end
end EMClassification
#print axioms EMClassification.actualS1_same_compact_copy_preserves_the_local_return_chart_regularity_receipt
