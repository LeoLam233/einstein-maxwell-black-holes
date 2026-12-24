import TOD4_TOD5_S1_ACTUAL_FIRST_RAW_TEMPORAL_THICKENING_RETAINS_THE_SAME_ORIGINAL_WIDENED_PATH_CAP_FOR_THE_WEAK_GRAPH
import TOD4_TOD5_S1_ACTUAL_THE_SAME_CANONICAL_WEAK_SECTION_PAYS_ITS_SIGNED_SECOND_CLOCK_IN_TRUE_COORDINATE_SOURCES
import TOD4_TOD5_S1_ACTUAL_COMPACT_ARTIFICIAL_RIM_GETS_TWO_DISJOINT_TRUE_LABELLED_SIGN_NEIGHBOURHOODS_R6
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Metrizable.Uniformity

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 3800000 in
/-- The second clock uses the actual first copy's existing
bounded widening and the same genuine compact weak graph.
From its compact artificial label rim avoiding the same old
labelled cut it generates the two closed sign buffers itself.
A compatible metric on the original open copy changes no
topology and identifies no extra labels. -/
theorem ClassificationInput.actualS1_first_copied_width_and_true_compact_artificial_labelled_rim_construct_the_second_strictly_temporal_signed_clock_with_actual_bases
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    (S₀ : ActualS1RetainedOriginalSides H x.val)
    (Q : Set M) (Qo : IsOpen Q) (π : M→M) (πC : ContinuousOn π Q)
    (V : (p : M)→TVec p)
    (VS : ∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime V p) z)
    (W : ActualS1FirstThickeningPhysicalWidth H Q π V)
    (L R : Set (ActualS1OriginalLabel H)) (Lc : IsCompact L) (Rc : IsCompact R)
    (RL : R⊆L) (LG : L⊆actualS1OriginalLabelledWeakSupport H x.val S₀)
    (miss : R⊆(closure (actualS1OriginalInteriorLabels H (H.cutComponent x.val)))ᶜ)
    (i : L→Q) (IE : IsClosedEmbedding i) (read : ∀ y : L,π (i y).val=y.val.point)
    (inverse : ∀ q∈range i,∃ e : OpenPartialHomeomorph Q M,q∈e.source∧
      EqOn (π∘(Subtype.val : Q→M)) e e.source) :
    let Γ := range i
    let P := actualS1OriginalLabelledOldSideBand H x.val S₀.past
    let F := actualS1OriginalLabelledOldSideBand H x.val S₀.future
    ∃ (UP UF : Set (ActualS1OriginalLabel H)) (τ : Q→ℝ) (J : Finset Γ)
      (E : Γ→OpenPartialHomeomorph Q M) (p : Γ→M) (U : Γ→Set Q),
      IsOpen UP ∧ IsOpen UF ∧ R∩P⊆UP ∧ R∩F⊆UF ∧
      Γ⊆⋃ j∈J,U j ∧
      (∀ j∈J,IsOpen (U j) ∧ U j⊆(E j).source ∧
        MapsTo (π∘(Subtype.val : Q→M)) (closure (U j)) (extChartAt STModel (p j)).source ∧ EqOn (π∘(Subtype.val : Q→M)) (E j) (E j).source) ∧
      (∀ j∈J,ContMDiffOn STModel 𝓘(ℝ,ℝ) ∞ (τ∘(E j).symm) ((E j) '' U j)) ∧
      (∀ j∈J,∀ y∈U j,∀ v : SpaceTimeModel,
        let e := extChartAt STModel (p j)
        let z := e (π y.val)
        let g := H.actualS1AuxiliaryWrittenMetric V (p j)
        let g₁ := coordTensor H.g (p j)
        chartB g z v v=1 → chartB g₁ z v v≤0 →
        chartB g₁ z v (writtenTime V (p j) z)≤0 →
        (1/2:ℝ)≤fderiv ℝ (τ∘(E j).symm∘e.symm) z v) ∧
      (∀ y : L,y.val∈UF→0<τ (i y))∧(∀ y : L,y.val∈UP→τ (i y)<0) := by
  intro Γ P F
  obtain ⟨UP,UF,AP,AF,UPo,UFo,APc,AFc,D,rp,rf,Lp,Lf,pP,fF,_,_⟩ :=
    H.actualS1_same_artificial_rim_has_two_compact_distinct_original_sign_bands x.val S₀ L R Lc Rc RL miss
  let PA : Set Q := i '' (Subtype.val ⁻¹' AP)
  let FA : Set Q := i '' (Subtype.val ⁻¹' AF)
  have imageCompact (A : Set (ActualS1OriginalLabel H)) (Ac : IsCompact A) (AL : A⊆L) :
      IsCompact (i '' (Subtype.val ⁻¹' A)) := by
    apply IsCompact.image _ IE.continuous
    rw [Subtype.isCompact_iff]
    have eq : (Subtype.val : L→ActualS1OriginalLabel H) '' (Subtype.val ⁻¹' A)=A := by
      ext t
      constructor
      · rintro ⟨z,Z,rfl⟩
        exact Z
      · intro T
        exact ⟨⟨t,AL T⟩,T,rfl⟩
    rwa [eq]
  have PAc : IsCompact PA := imageCompact AP APc (pP.trans inter_subset_left)
  have FAc : IsCompact FA := imageCompact AF AFc (fF.trans inter_subset_left)
  have D' : Disjoint FA PA := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,A,rfl⟩ ⟨b,B,E⟩
    have J : b=a := IE.isEmbedding.injective E
    exact Set.disjoint_left.mp D B (J.symm ▸ A)
  let _ : CompactSpace L := isCompact_iff_compactSpace.mp Lc
  have Γc : IsCompact Γ := isCompact_range IE.continuous
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace SpaceTimeModel M
  let _ : LocallyCompactSpace Q := Qo.locallyCompactSpace
  let _ : MetricSpace Q := TopologicalSpace.metrizableSpaceMetric Q
  obtain ⟨C,Cc,_,CI,_⟩ := exists_compact_closed_between Γc isOpen_univ (subset_univ Γ)
  let π₀ : Q→M := π∘Subtype.val
  have pc : Continuous π₀ := continuousOn_iff_continuous_domRestrict.mp πC
  let Z := interior W.Z
  have ZB : Z⊆W.B := interior_subset.trans W.insideBZ
  have Zq : MapsTo π₀ C Z := fun y _=>W.image y.property
  have cap (A : ActualS1WidenedFiniteUnitWord H V W.ε W.B)
      (P : MapsTo A.curve (Icc (0:ℝ) (A.t A.n)) Z) : A.t A.n<W.length :=
    W.cap A (P.mono_right interior_subset)
  have LA : ∀ y : L,i y∈FA→y.val∈F := by
    rintro y ⟨q,Q,E⟩
    have Y : q=y := IE.isEmbedding.injective E
    exact (fF (Y ▸ Q)).2
  have RA : ∀ y : L,i y∈PA→y.val∈P := by
    rintro y ⟨q,Q,E⟩
    have Y : q=y := IE.isEmbedding.injective E
    exact (pP (Y ▸ Q)).2
  obtain ⟨τ,J,E,p,U,cov,box,sm,tc,σF,σP⟩ :=
    H.actualS1_canonical_weak_graph_has_its_own_original_two_sign_temporal_function_in_true_coordinate_sources x.val x.property S₀ V VS
      W.B Z Z W.compactB ZB Subset.rfl isOpen_interior
        (fun y Y=>(W.future y (ZB Y)).1) W.future W.ε W.length W.εpos cap
        L i IE π₀ pc read LG Γc C FA PA Cc CI Zq FAc PAc
        (image_subset_range _ _) (image_subset_range _ _) D' LA RA inverse
  refine ⟨UP,UF,τ,J,E,p,U,UPo,UFo,rp,rf,cov,box,sm,tc,?_,?_⟩
  · exact fun y Y=>σF _ ⟨y,Lf ⟨y.property,Y⟩,rfl⟩
  · exact fun y Y=>σP _ ⟨y,Lp ⟨y.property,Y⟩,rfl⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_first_copied_width_and_true_compact_artificial_labelled_rim_construct_the_second_strictly_temporal_signed_clock_with_actual_bases

