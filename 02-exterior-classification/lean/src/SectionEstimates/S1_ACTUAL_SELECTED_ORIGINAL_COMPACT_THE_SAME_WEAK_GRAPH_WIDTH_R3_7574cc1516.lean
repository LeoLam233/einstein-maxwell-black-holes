import TOD4_TOD5_S1_ACTUAL_FIRST_RAW_TEMPORAL_THICKENING_RETAINS_THE_SAME_ORIGINAL_WIDENED_PATH_CAP_FOR_THE_WEAK_GRAPH
import TOD4_TOD5_S1_ACTUAL_ORDINARY_COMPACT_PHASE_EXCLUSIONS_CAN_USE_THE_SAME_SELECTED_LABELLED_OLD_CUT_R4
import TOD4_TOD5_S1_ACTUAL_FIRST_TRUE_TEMPORAL_ATLAS_AND_ORIGINAL_COMPACT_CUT_PRODUCE_THEIR_HAUSDORFF_VERTICAL_BASE_R7

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 5500000 in
/-- The original compact separated cut constructs its actual
first temporal clock, motion, and open Hausdorff short vertical
base in its own physical thickening. The same compact labelled
cut embeds in that base. The remaining original geometric
premise is precisely the two ordinary no-imprisonment
contradictions on the genuine horizon components. -/
theorem ClassificationInput.actualS1_actual_selected_compact_cut_constructor_keeps_its_true_short_vertical_base_and_weak_graph_width
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.cutInExterior) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ (C : Set L) (_Cc : IsCompact C)
      (_selected : C⊆closure (H.otherEndActualSeparatedOriginalCut x₀.val)),
      let E := (fun x : L=>x.point) '' C
      (∀ (V : (x : M)→TVec x),
        (∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime V p) z) →
        (∀ x∈E,FutureTimelike H.g H.timeDirection x (V x)) →
        ActualS1SelectedTwoOrdinaryNoOrbitBranches H x₀ V E) →
      ∃ (K : Set L) (f : K→M) (Q : Set M) (π : M→M) (V : (x : M)→TVec x),
        let G := f '' (Subtype.val ⁻¹' C)
        let D : Set Q := Subtype.val ⁻¹' G
        IsClosedEmbedding f∧C⊆interior K∧range f⊆H.outside∧
        IsOpen Q∧G⊆Q∧ContMDiffOn STModel STModel ∞ π Q∧
        (∀ x : K,f x∈Q→π (f x)=x.val.point) ∧
        Nonempty (ActualS1FirstThickeningPhysicalWidth H Q π V) ∧
        ∃ (τ : Q→ℝ) (U : Set Q) (r : ℝ) (Φ : Q×ℝ→Q) (DU : D⊆U),
          let φ := fun p : ℝ×Q=>Φ (p.2,p.1)
          ∃ A : ActualS1ShortLocalFlowData U φ r,
            let R := actualS1ShortLocalFlowSetoid U φ r A
            let p : U→Quotient R := Quotient.mk R
            IsOpen U∧IsOpenQuotientMap p∧T2Space (Quotient R)∧
            Topology.IsClosedEmbedding (fun x : D=>p ⟨x.val,DU x.property⟩) ∧
            ∀ x∈U,∀ t∈Icc (-r) r,τ (Φ (x,t))=τ x+t := by
  classical
  intro L C Cc sel E branches
  have EC : IsCompact E := Cc.image OriginalExteriorSideGerm.point_continuous
  have ES : E⊆OriginalExteriorSideGerm.point '' closure (H.otherEndActualSeparatedOriginalCut x₀.val) :=
    image_mono sel
  have old (x : L) (X : x∈C) : x.point∈closure (range H.cut.inclusion) :=
    H.actualS1_chosen_labelled_old_cut_closure_projects_inside_the_original_cut_closure x₀ x (sel X)
  obtain ⟨K,f,Q,π,V,FE,CK,out,Qo,GQ,PS,same,VS,fut,width,τ,J,A,p,U,cov,rooms,τS,margin⟩ :=
    H.actualS1_original_first_true_temporal_keeps_its_same_original_width_for_the_weak_graph C Cc old
      (fun V VS future=>
        H.actualS1_compact_physical_phase_carrier_keeps_the_same_selected_cut_for_both_ordinary_exclusions
          x₀ V E EC ES (branches V VS future))
  let D : Set Q := Subtype.val ⁻¹' (f '' (Subtype.val ⁻¹' C))
  let q : C→K := fun x=>⟨x.val,interior_subset (CK x.property)⟩
  have fact (x : C) : f (q x)∈Q := GQ ⟨q x,x.property,rfl⟩
  let j : C→Q := fun x=>⟨f (q x),fact x⟩
  have jC : Continuous j := (FE.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have Dj : D=range j := by
    ext x
    constructor
    · rintro ⟨y,Y,E'⟩
      exact ⟨⟨y.val,Y⟩,Subtype.ext E'⟩
    · rintro ⟨x,rfl⟩
      exact ⟨q x,x.property,rfl⟩
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp Cc
  have DC : IsCompact D := Dj.symm ▸ isCompact_range jC
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace SpaceTimeModel M
  let _ : LocallyCompactSpace Q := Qo.locallyCompactSpace
  let P : Q→M := π∘Subtype.val
  have PC : Continuous P := continuousOn_iff_continuous_domRestrict.mp PS.continuousOn
  have projected (x : D) : ∃ u∈C,P x.val=u.point := by
    obtain ⟨y,Y,E'⟩ := x.property
    refine ⟨y.val,Y,?_⟩
    change π x.val.val=y.val.point
    rw [←E']
    exact same y (E'.symm ▸ x.val.property)
  have cOld (x : Q) (X : x∈D) : P x∈closure (range H.cut.inclusion) := by
    obtain ⟨u,Y,H'⟩ := projected ⟨x,X⟩
    rw [H']
    exact old u Y
  have cPhys (x : Q) (X : x∈D) : P x∈closure H.outside := by
    obtain ⟨u,_,H'⟩ := projected ⟨x,X⟩
    rw [H']
    exact original_actual_side_germ_base_point_in_exterior_closure H.outside u
  let ι := {i : D // i∈J}
  have cover : D⊆⋃ i : ι,U i.val := by
    intro x X
    obtain ⟨i,F⟩ := mem_iUnion.mp (cov X)
    obtain ⟨I,B⟩ := mem_iUnion.mp F
    exact mem_iUnion.mpr ⟨⟨i,I⟩,B⟩
  obtain ⟨W,r,Φ,DW,sFlow,Wo,base,haus,emb,clock⟩ :=
    H.actualS1_original_first_temporal_atlas_constructs_its_true_Hausdorff_short_vertical_base P PC τ V D DC cOld cPhys
      (fun i : ι=>A i.val) (fun i : ι=>p i.val) (fun i : ι=>U i.val)
      (fun i=>(rooms i.val i.property).1) cover
      (fun i=>(rooms i.val i.property).2.1) (fun i=>(rooms i.val i.property).2.2.1)
      (fun i=>(rooms i.val i.property).2.2.2) (fun i=>τS i.val i.property) VS
      (fun _ x _=>fut x.val x.property) (fun i=>margin i.val i.property)
  exact ⟨K,f,Q,π,V,FE,CK,out,Qo,GQ,PS,same,width,τ,W,r,Φ,DW,sFlow,Wo,base,haus,emb,clock⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_actual_selected_compact_cut_constructor_keeps_its_true_short_vertical_base_and_weak_graph_width
