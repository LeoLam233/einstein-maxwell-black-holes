import TOD4_TOD5_S1_ACTUAL_THE_FIRST_RAW_TEMPORAL_THICKENING_KEEPS_ITS_EXACT_ORIGINAL_LABELLED_OPEN_EXTERIOR_WITH_THE_SAME_WIDTH_R2
import TOD4_TOD5_S1_ACTUAL_ORDINARY_COMPACT_PHASE_EXCLUSIONS_CAN_USE_THE_SAME_SELECTED_LABELLED_OLD_CUT_R4
import TOD4_TOD5_S1_ACTUAL_THE_GENUINE_COMPACT_FIRST_CLOCK_RETAINS_ITS_LARGER_PHYSICAL_ODE_TUBE_WHEN_THE_QUOTIENT_IS_SHORTENED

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
theorem ClassificationInput.actualS1_original_selected_first_clock_keeps_its_real_labelled_DOC_and_its_one_larger_tube_with_every_short_quotient
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.cutInExterior) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ (C : Set L) (_Cc : IsCompact C)
      (_selected : C⊆closure (H.otherEndActualSeparatedOriginalCut x₀.val)),
      let E := (fun x : L=>x.point) '' C
      (∀ (V : (x : M)→TVec x),
        (∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime V p) z) →
        (∀ x∈E,FutureTimelike H.g H.timeDirection x (V x)) →
        ActualS1SelectedTwoOrdinaryNoOrbitBranches H x₀ V E) →
      ∃ (K : Set L) (f : K→M) (Q D₀ : Set M) (π : M→M) (V : (x : M)→TVec x),
        let G := f '' (Subtype.val ⁻¹' C)
        let D : Set Q := Subtype.val ⁻¹' G
        IsClosedEmbedding f∧C⊆interior K∧range f⊆H.outside∧
        IsOpen Q∧G⊆Q∧ContMDiffOn STModel STModel ∞ π Q∧
        IsOpen D₀ ∧ D₀=Q∩f '' (Subtype.val ⁻¹' (interior K∩{x : L|x.point∈H.outside})) ∧
        MapsTo π D₀ H.outside ∧
        (∀ x : K,f x∈Q→π (f x)=x.val.point) ∧
        (∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime V p) z) ∧
        (∀ x∈Q,FutureTimelike H.g H.timeDirection (π x) (V (π x))) ∧
        Nonempty (ActualS1FirstThickeningPhysicalWidth H Q π V) ∧
        ∃ (τ : Q→ℝ) (J : Finset D) (A : D→OpenPartialHomeomorph Q M) (p : D→M) (W : D→Set Q),
          D⊆⋃ i∈J,W i ∧ (∀ i∈J,IsOpen (W i)∧W i⊆(A i).source∧
            EqOn (π∘(Subtype.val : Q→M)) (A i) (A i).source∧
            MapsTo (π∘(Subtype.val : Q→M)) (W i) (extChartAt STModel (p i)).source)∧
          (∀ i∈J,ContMDiffOn STModel 𝓘(ℝ,ℝ) ∞ (τ∘(A i).symm) ((A i) '' W i)) ∧
          (∀ i∈J,∀ x∈W i,∀ u : SpaceTimeModel,
            let e := extChartAt STModel (p i)
            let z := e (π x.val)
            let g := H.actualS1AuxiliaryWrittenMetric V (p i)
            let g₁ := coordTensor H.g (p i)
            chartB g z u u=1→chartB g₁ z u u≤0→chartB g₁ z u (writtenTime V (p i) z)≤0 →
            (1/2:ℝ)≤fderiv ℝ (τ∘(A i).symm∘e.symm) z u) ∧
          ∃ (B : Set Q) (b : ℝ) (Φ : Q×ℝ→Q),
            IsOpen B ∧ D⊆B ∧ 0<b ∧ ContinuousOn Φ (B×ˢIcc (-b) b) ∧
            (∀ x∈B,Φ (x,0)=x) ∧ ActualS1RestartVerticalGerm B b Φ ∧
            (∀ x∈B,∃ N : ActualS1PhysicalTemporalNativeRoom (π∘Subtype.val) τ V,
              ∀ t∈Ioo (-b) b,N.readsArc (fun s=>Φ (x,s)) t) ∧
            (∀ x∈B,∀ t∈Icc (-b) b,τ (Φ (x,t))=τ x+t ∧
              (t<0→Chronological H.g H.timeDirection (π (Φ (x,t)).val) (π x.val))∧
              (0<t→Chronological H.g H.timeDirection (π x.val) (π (Φ (x,t)).val))) ∧
            ∀ δ>0,∃ (U : Set Q) (r : ℝ) (DU : D⊆U),
          let φ := fun p : ℝ×Q=>Φ (p.2,p.1)
          ∃ A : ActualS1ShortLocalFlowData U φ r,
            let R := actualS1ShortLocalFlowSetoid U φ r A
            let p : U→Quotient R := Quotient.mk R
            IsOpen U∧IsOpenQuotientMap p∧T2Space (Quotient R)∧
            Topology.IsClosedEmbedding (fun x : D=>p ⟨x.val,DU x.property⟩) ∧
            U⊆B ∧ 0<r ∧ r≤δ ∧ 3*r≤b ∧ ContinuousOn Φ (U×ˢIcc (-r) r) ∧
            (∀ x∈U,∃ N : ActualS1PhysicalTemporalNativeRoom (π∘Subtype.val) τ V,
              ∀ t∈Icc (-r) r,N.readsArc (fun s=>Φ (x,s)) t) ∧
            ∀ x∈U,∀ t∈Icc (-r) r,τ (Φ (x,t))=τ x+t := by
  classical
  intro L C Cc sel E branches
  have EC : IsCompact E := Cc.image OriginalExteriorSideGerm.point_continuous
  have ES : E⊆OriginalExteriorSideGerm.point '' closure (H.otherEndActualSeparatedOriginalCut x₀.val) :=
    image_mono sel
  have old (x : L) (X : x∈C) : x.point∈closure (range H.cut.inclusion) :=
    H.actualS1_chosen_labelled_old_cut_closure_projects_inside_the_original_cut_closure x₀ x (sel X)
  obtain ⟨K,f,Q,D₀,π,V,FE,CK,out,Qo,GQ,PS,D₀o,D₀E,D₀X,same,VS,fut,width,τ,J,A,p,U,cov,rooms,τS,margin⟩ :=
    H.actualS1_first_true_temporal_keeps_its_exact_open_separated_DOC_for_the_same_weak_graph C Cc old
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
  refine ⟨K,f,Q,D₀,π,V,FE,CK,out,Qo,GQ,PS,D₀o,D₀E,D₀X,same,VS,fut,width,τ,J,A,p,U,cov,rooms,τS,margin,?_⟩
  exact H.actualS1_original_first_temporal_atlas_keeps_the_full_joint_true_vertical_and_every_shorter_Hausdorff_base
    P PC τ V D DC cOld cPhys
      (fun i : ι=>A i.val) (fun i : ι=>p i.val) (fun i : ι=>U i.val)
      (fun i=>(rooms i.val i.property).1) cover
      (fun i=>(rooms i.val i.property).2.1) (fun i=>(rooms i.val i.property).2.2.1)
      (fun i=>(rooms i.val i.property).2.2.2) (fun i=>τS i.val i.property) VS
      (fun _ x _=>fut x.val x.property) (fun i=>margin i.val i.property)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_selected_first_clock_keeps_its_real_labelled_DOC_and_its_one_larger_tube_with_every_short_quotient
