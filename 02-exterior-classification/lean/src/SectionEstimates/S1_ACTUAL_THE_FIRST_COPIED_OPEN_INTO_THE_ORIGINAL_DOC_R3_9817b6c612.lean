import TOD4_TOD5_S1_ACTUAL_ONE_SELECTED_FIRST_CLOCK_KEEPS_THE_EXACT_LABELLED_EXTERIOR_AND_THE_GENUINE_LONG_AND_SHORT_TUBES_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_CANONICAL_INTERIOR_HOMEOMORPH
import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_ALL_CLOSURE_ATLAS_WINDOW

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 2800000 in
/-- On the genuine open exterior of the first copied
thickening, its physical projection is one open embedding
in the original DOC. This makes the actual thin-band
assignment a statement on the original DOC itself. The
claim is only about the true open interior, not about
different boundary labels above the same physical point. -/
theorem ClassificationInput.actualS1_the_first_copied_open_exterior_projects_as_one_open_embedding_into_the_original_DOC
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    let I : Set L := {x | x.point∈H.outside}
    ∀ (K : Set L) (f : K→M) (_FE : IsEmbedding f)
      (Q D₀ : Set M) (_o : IsOpen D₀)
      (_exact : D₀=Q∩f '' (Subtype.val ⁻¹' (interior K∩I)))
      (π : M→M)
      (_back : ∀ x : K,f x∈Q→π (f x)=x.val.point)
      (pay : MapsTo π D₀ H.outside),
      IsOpenEmbedding (fun x : D₀=>(⟨π x.val,pay x.property⟩ : H.outside)) := by
  intro L I K f FE Q D₀ o E π back pay
  classical
  have readD (x : D₀) : x.val∈Q∩f '' (Subtype.val ⁻¹' (interior K∩I)) :=
    (congrArg (fun T : Set M=>x.val∈T) E).mp x.property
  have R (x : D₀) : ∃ k : K,k.val∈interior K∩I∧f k=x.val := by
    exact (readD x).2
  let k (x : D₀) := Classical.choose (R x)
  have ki (x : D₀) : (k x).val∈interior K∩I := (Classical.choose_spec (R x)).1
  have kf (x : D₀) : f (k x)=x.val := (Classical.choose_spec (R x)).2
  have kq (x : D₀) : f (k x)∈Q := by
    rw [kf]
    exact (readD x).1
  have kC : Continuous k := by
    apply FE.isInducing.continuous_iff.mpr
    have V : f∘k=(Subtype.val : D₀→M) := funext kf
    rw [V]
    exact continuous_subtype_val
  let j (x : D₀) : I := ⟨(k x).val,(ki x).2⟩
  have jC : Continuous j := (continuous_subtype_val.comp kC).subtype_mk _
  have ji : Injective j := by
    intro x y E
    apply Subtype.ext
    have R' : k x=k y := Subtype.ext (congrArg (fun v : I=>v.val) E)
    exact ((kf x).symm.trans (congrArg f R')).trans (kf y)
  have jo : IsOpenMap j := by
    intro W Wo
    let U := (Subtype.val : D₀→M) '' W
    have Uo : IsOpen U := o.isOpenMap_subtype_val _ Wo
    have Ao : IsOpen (f ⁻¹' U) := Uo.preimage FE.continuous
    obtain ⟨B,Bo,N⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp Ao
    have eq : j '' W=(Subtype.val : I→L) ⁻¹' (interior K∩B) := by
      ext y
      constructor
      · rintro ⟨x,X,rfl⟩
        refine ⟨(ki x).1,?_⟩
        change k x∈Subtype.val ⁻¹' B
        rw [N]
        exact ⟨x,X,(kf x).symm⟩
      · rintro ⟨Y,Z⟩
        let l : K := ⟨y.val,interior_subset Y⟩
        have H' : l∈Subtype.val ⁻¹' B := Z
        rw [N] at H'
        obtain ⟨x,X,R⟩ := H'
        have eq : k x=l := FE.injective ((kf x).trans R)
        exact ⟨x,X,Subtype.ext (congrArg (fun k : K=>k.val) eq)⟩
    rw [eq]
    exact (isOpen_interior.inter Bo).preimage continuous_subtype_val
  have J : IsOpenEmbedding j := Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨jC,ji,jo⟩
  have B' (x : M) (X : x∈H.outside) : OriginalLocalExteriorBranchPair H.outside x := by
    let B := Classical.choice (H.original_exterior_actual_atlas_window_at_all_closure (subset_closure X))
    exact Classical.choose (B.pairing x B.center)
  let A := originalActualExteriorInteriorHomeomorph H.outside B'
  have eq : (fun x : D₀=>(⟨π x.val,pay x.property⟩ : H.outside))=A.symm∘j := by
    funext x
    apply Subtype.ext
    change π x.val=(k x).val.point
    rw [←kf x,back (k x) (kq x)]
  rw [eq]
  exact A.symm.isOpenEmbedding.comp J

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_the_first_copied_open_exterior_projects_as_one_open_embedding_into_the_original_DOC

