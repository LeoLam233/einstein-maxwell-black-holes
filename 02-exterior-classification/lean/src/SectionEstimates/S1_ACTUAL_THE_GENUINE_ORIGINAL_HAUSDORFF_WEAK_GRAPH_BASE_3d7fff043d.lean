import TOD4_TOD5_S1_ACTUAL_THE_GENUINE_TRUNCATED_OLD_CUT_CONTAINS_ALL_ORIGINAL_LAMBDA_AND_RETAINS_ITS_LOCAL_LABELLED_CLOSURE_R2
import TOD4_TOD5_S1_ACTUAL_SELECTED_ORIGINAL_COMPACT_CUT_PRODUCES_ITS_TRUE_VERTICAL_BASE_AND_PRESERVES_THE_SAME_WEAK_GRAPH_WIDTH_R3

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- The actual compact K of C30R 4.1 is the closure of the
original retained old cut truncated at the same physical selected
radius, with exactly the same labels. -/
def ClassificationInput.actualS1SelectedTruncatedOldClosure
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.cutInExterior) (r : ℝ) :
    Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) :=
  closure {l | l∈H.otherEndActualSeparatedOriginalCut x₀.val ∧ l.point∉endTail H.selectedEnd.ι r}

set_option maxHeartbeats 5300000 in
/-- Every sufficiently distant actual original truncation constructs
its own first temporal chart system and genuine Hausdorff weak
vertical base with the whole original generator boundary inside.
Only the two ordinary exclusions on that same selected Λ remain.
The wider cone length price is the one actually used to construct
the first clock, and survives for the second deformation clock. -/
theorem ClassificationInput.actualS1_same_native_radial_truncation_builds_its_own_vertical_base_under_the_two_selected_ordinary_exclusions
    (H : ClassificationInput (M:=M) (S:=S)) (hCore : H.OriginalMarkedCofinalCore)
    (x₀ : H.cutInExterior) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    let A := H.otherEndActualSeparatedOriginalCut x₀.val
    ∃ r₀>H.R, ∀ r≥r₀,
      let C := H.actualS1SelectedTruncatedOldClosure x₀ r
      let E := (fun u : L=>u.point) '' C
      IsCompact C∧closure A \ A⊆C∧
      ((∀ (V : (x : M)→TVec x),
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
        ∃ (τ : Q→ℝ) (U : Set Q) (d : ℝ) (Φ : Q×ℝ→Q) (DU : D⊆U),
          let φ := fun p : ℝ×Q=>Φ (p.2,p.1)
          ∃ A' : ActualS1ShortLocalFlowData U φ d,
            let R := actualS1ShortLocalFlowSetoid U φ d A'
            let p : U→Quotient R := Quotient.mk R
            IsOpen U∧IsOpenQuotientMap p∧T2Space (Quotient R)∧
            Topology.IsClosedEmbedding (fun x : D=>p ⟨x.val,DU x.property⟩) ∧
            ∀ x∈U,∀ t∈Icc (-d) d,τ (Φ (x,t))=τ x+t) := by
  intro L A
  obtain ⟨r₀,hr₀,Hr⟩ :=
    H.actualS1_true_far_truncations_retain_the_same_labelled_old_cut_closure_off_the_closed_tail hCore x₀
  refine ⟨r₀,hr₀,?_⟩
  intro r hr C E
  obtain ⟨Cc,CS,_,ΛU,EQ⟩ := Hr r hr
  have ΛC : closure A \ A⊆C := by
    intro l L'
    have near : l∈closure A∩_ := ⟨L'.1,ΛU L'⟩
    rw [EQ] at near
    exact near.1
  refine ⟨Cc,ΛC,?_⟩
  exact H.actualS1_actual_selected_compact_cut_constructor_keeps_its_true_short_vertical_base_and_weak_graph_width
    x₀ C Cc CS

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_native_radial_truncation_builds_its_own_vertical_base_under_the_two_selected_ordinary_exclusions
