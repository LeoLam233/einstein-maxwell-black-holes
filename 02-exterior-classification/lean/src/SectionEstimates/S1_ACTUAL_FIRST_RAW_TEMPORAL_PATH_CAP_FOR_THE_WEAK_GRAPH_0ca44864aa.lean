import TOD4_TOD5_S1_ACTUAL_RAW_C30R_SEPARATED_COMPACT_THICKENING_HAS_TRUE_LOCAL_PROJECTION_CHARTS_AND_THE_SAME_ORIGINAL_MARKINGS_R4
import TOD4_TOD5_S1_ACTUAL_FIRST_TEMPORAL_SCALAR_RETAINS_ITS_TRUE_NATIVE_SOURCE_WINDOWS_BEFORE_THE_WEAK_GRAPH
import TOD4_TOD5_S1_ACTUAL_RAW_COMPACT_WIDENING_REDUCES_TO_ONLY_THE_TWO_TRUE_ORDINARY_ORBIT_EXCLUSIONS_R3

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- The first original compact thickening retains the very
same widened path cap. Any later weak graph kept in the image
of this true window can reuse it, rather than needing a new
no-imprisonment proof on its null contact faces. -/
structure ActualS1FirstThickeningPhysicalWidth
    (H : ClassificationInput (M:=M) (S:=S)) (Q : Set M) (π : M→M) (V : (x : M)→TVec x) where
  B : Set M
  Z : Set M
  compactB : IsCompact B
  insideBZ : Z⊆B
  image : MapsTo π Q (interior Z)
  future : ∀ z∈B,FutureTimelike H.g H.timeDirection z (V z)
  ε : ℝ
  εpos : 0<ε
  length : ℝ
  cap : ∀ W : ActualS1WidenedFiniteUnitWord H V ε B,
    MapsTo W.curve (Icc (0:ℝ) (W.t W.n)) Z→W.t W.n<length

set_option maxHeartbeats 3400000 in
/-- The original compact separated truncation has its own first
local temporal function on its own constructed true thickening.
No prepared weak graph, smooth time, time field or independently
supplied original thickening is used. The only remaining geometric
inputs here are the two original ordinary no-imprison terminal
contradictions, as identified by the physical phase reduction. -/
theorem ClassificationInput.actualS1_original_first_true_temporal_keeps_its_same_original_width_for_the_weak_graph
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ (C : Set L) (_Cc : IsCompact C)
      (_old : ∀ x∈C,x.point∈closure (range H.cut.inclusion)),
      let A := (fun x : L=>x.point) '' C
      (∀ (V : (x : M)→TVec x),
        (∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime V p) z) →
        (∀ x∈A,FutureTimelike H.g H.timeDirection x (V x)) →
        ActualS1OriginalTwoOrdinaryNoOrbitBranches H V A) →
      ∃ (K : Set L) (f : K→M) (Q : Set M) (π : M→M) (V : (x : M)→TVec x),
        let G := f '' (Subtype.val ⁻¹' C)
        let D : Set Q := Subtype.val ⁻¹' G
        IsClosedEmbedding f∧C⊆interior K∧range f⊆H.outside ∧
        IsOpen Q∧G⊆Q∧ContMDiffOn STModel STModel ∞ π Q∧
        (∀ x : K,f x∈Q→π (f x)=x.val.point) ∧
        (∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime V p) z) ∧
        (∀ x∈Q,FutureTimelike H.g H.timeDirection (π x) (V (π x))) ∧
        Nonempty (ActualS1FirstThickeningPhysicalWidth H Q π V) ∧
        ∃ (τ : Q→ℝ) (J : Finset D) (E : D→OpenPartialHomeomorph Q M) (p : D→M) (U : D→Set Q),
          D⊆⋃ i∈J,U i ∧(∀ i∈J,IsOpen (U i)∧U i⊆(E i).source∧
            EqOn (π∘(Subtype.val : Q→M)) (E i) (E i).source∧
            MapsTo (π∘(Subtype.val : Q→M)) (U i) (extChartAt STModel (p i)).source)∧
          (∀ i∈J,ContMDiffOn STModel 𝓘(ℝ,ℝ) ∞ (τ∘(E i).symm) ((E i) '' U i)) ∧
          ∀ i∈J,∀ x∈U i,∀ u : SpaceTimeModel,
            let e := extChartAt STModel (p i)
            let z := e (π x.val)
            let g := H.actualS1AuxiliaryWrittenMetric V (p i)
            let g₁ := coordTensor H.g (p i)
            chartB g z u u=1→chartB g₁ z u u≤0→chartB g₁ z u (writtenTime V (p i) z)≤0 →
            (1/2:ℝ)≤fderiv ℝ (τ∘(E i).symm∘e.symm) z u := by
  classical
  intro L C Cc old A branches
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace SpaceTimeModel M
  have AC : IsCompact A := Cc.image OriginalExteriorSideGerm.point_continuous
  have AO : A⊆closure (range H.cut.inclusion) := by rintro _ ⟨x,X,rfl⟩; exact old x X
  have AX : A⊆closure H.outside := by
    rintro _ ⟨x,X,rfl⟩
    exact original_actual_side_germ_base_point_in_exterior_closure H.outside x
  obtain ⟨B,Z,V,ε,ε0,L₀,BC,_,_,AZ,ZB,VS,VT,cap⟩ :=
    H.actualS1_original_compact_positive_widening_needs_only_ordinary_phase_exclusions A AC AO AX
      univ isOpen_univ (subset_univ _) branches
  obtain ⟨K,f,Y,U,π,_,CK,fE,FD,Yo,_,_,CY,PS,read,charts⟩ :=
    H.actualS1_raw_same_original_compact_cut_constructs_the_actual_thickening_local_projections C Cc
  let D := f '' (Subtype.val ⁻¹' C)
  have DC : IsCompact D := by
    let a : C→K := fun x=>⟨x.val,interior_subset (CK x.property)⟩
    have aC : Continuous a := continuous_subtype_val.subtype_mk _
    have E : D=range (f∘a) := by
      ext z; constructor
      · rintro ⟨x,X,rfl⟩
        exact ⟨⟨x.val,X⟩,rfl⟩
      · rintro ⟨x,rfl⟩
        exact ⟨a x,x.property,rfl⟩
    let _ : CompactSpace C := isCompact_iff_compactSpace.mp Cc
    rw [E]
    exact isCompact_range (fE.continuous.comp aC)
  let Q := Y∩π ⁻¹' interior Z
  have Qo : IsOpen Q := PS.continuousOn.isOpen_inter_preimage Yo isOpen_interior
  have DQ : D⊆Q := by
    rintro _ ⟨x,X,rfl⟩
    have y : f x∈Y := CY x X
    refine ⟨y,?_⟩
    change π (f x)∈interior Z
    rw [read x y]
    exact AZ ⟨x.val,X,rfl⟩
  let _ : LocallyCompactSpace Q := Qo.locallyCompactSpace
  let Kq : Set Q := Subtype.val ⁻¹' D
  let rel (x : D) : Q := ⟨x.val,DQ x.property⟩
  have relC : Continuous rel := continuous_subtype_val.subtype_mk _
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp DC
  have KqC : IsCompact Kq := by
    have E : Kq=range rel := by
      ext z; constructor
      · intro Z
        exact ⟨⟨z.val,Z⟩,rfl⟩
      · rintro ⟨y,rfl⟩
        exact y.property
    rw [E]
    exact isCompact_range relC
  let πq : Q→M := π∘Subtype.val
  have πC : Continuous πq := continuousOn_iff_continuous_domRestrict.mp (PS.continuousOn.mono inter_subset_left)
  have boxes (x : Q) (X : x∈Kq) :
      ∃ F : OpenPartialHomeomorph Q M,x∈F.source∧F.source⊆univ∧EqOn πq F F.source := by
    have xD : x.val∈D := X
    obtain ⟨l,L,eq⟩ := xD
    obtain ⟨E,E₁,_,E₂⟩ := charts l L
    let _ : Nonempty Q := ⟨x⟩
    let E₀ := Qo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : Q→M)
    let F := E₀.trans E
    have XF : x∈F.source := by
      change x∈univ∧x.val∈E.source
      refine ⟨mem_univ x,?_⟩
      rwa [←eq]
    exact ⟨F,XF,subset_univ _,fun y Y=>E₂ Y.2⟩
  have Bq : MapsTo πq univ B := fun x _=>ZB (interior_subset x.property.2)
  have Zq : MapsTo πq univ Z := fun x _=>interior_subset x.property.2
  have Vb (x : M) (X : x∈B) : H.g x (V x) (V x)<0 := (VT x X).1
  have τ := H.actualS1_first_temporal_scalar_requires_only_true_width_and_keeps_its_native_windows
    V ε ε0 (interior Z) isOpen_interior (fun x X=>Vb x (ZB (interior_subset X))) VS
    πq πC Kq univ KqC (subset_univ _) (fun x _=>x.property.2) boxes B Z Bq Zq Vb
    (max L₀ 0) (le_max_right _ _) (fun W X=>(cap W X).le.trans (le_max_left _ _))
  obtain ⟨t,J,E,p,U,cov,W,sm,margin⟩ := τ
  have fut (x : M) (X : x∈Q) : FutureTimelike H.g H.timeDirection (π x) (V (π x)) :=
    VT (π x) (ZB (interior_subset X.2))
  refine ⟨K,f,Q,π,V,fE,CK,FD,Qo,DQ,PS.mono inter_subset_left,fun x X=>read x X.1,VS,fut,
    ⟨⟨B,Z,BC,ZB,fun x X=>X.2,VT,ε,ε0,L₀,cap⟩⟩,t,J,E,p,U,cov,fun i I=>⟨(W i I).1,(W i I).2.1,(W i I).2.2.1,(W i I).2.2.2.1⟩,sm,margin⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_first_true_temporal_keeps_its_same_original_width_for_the_weak_graph



