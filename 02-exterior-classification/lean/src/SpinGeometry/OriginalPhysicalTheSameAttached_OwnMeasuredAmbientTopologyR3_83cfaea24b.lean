import C30RSeatSpin.OriginalPhysicalTheSameRegularRimsDirectlyConstructTheirOwnFilledHalfAndPreserveTheCompleteUnboundedCompactCore
import C30RSeatSpin.OriginalPhysicalTheGenuineAllExtremeMeasuredDoubleReturnsZeroDefectAndImprovedSpinToItsSameGaussBookR5

/-! The Hausdorff, countability, and measured-Dirac ambient conditions
of the finite double are consequences of its actual log collar
attachment and its own signed spatial charts, not independent
assumptions about a new doubled carrier. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Tod4 SpinEnd SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

theorem the_actual_regular_finite_double_supplies_its_own_hausdorff_countable_locally_compact_normal_and_sigma_compact_ambient_topology
    {Q J:Type*} {Y:J→Type*}
    [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q] [Nonempty Q] [Fintype J]
    [∀j,TopologicalSpace (Y j)] [∀j,T2Space (Y j)] [∀j,CompactSpace (Y j)]
    [∀j,ChartedSpace (ℝ×ℝ) (Y j)]
    (W:∀j:J,ActualTopologicalProductCollar Q (Y j))
    (sep:Pairwise fun i j=>Disjoint ((W i).U:Set Q) ((W j).U:Set Q)) :
    let U:=fun j=>(W j).U
    let L:=fun j=>Real.exp (-(W j).lower)
    let charts:=fun j=>actualSpinFiniteRegularHalfProductOfItsOwnLogarithmicCollar (W j)
    let D:=theSameActualRegularFiniteFaceAttachment U L charts sep
    ∀ (b:D.Space→ℝ) (bn:∀x,0≤b x) (A:ActualSpatialMetricAtlas (ActualSpinCompactHeightDouble b)),
      let X:=ActualSpinCompactHeightDouble b
      T2Space X ∧ SecondCountableTopology X ∧ Nonempty X ∧
        LocallyCompactSpace X ∧ NormalSpace X ∧ SigmaCompactSpace X := by
  intro U L charts D b bn A X
  have pos (j:J):0<L j:=Real.exp_pos _
  have cut (j:J) : ∃r:ℝ,0<r ∧ ∀ s : ℝ, 0 < s → s < r →
      IsClosed {q:Q|∃h:q∈U j,((charts j) ⟨q,h⟩).2.val≤s} :=
    ⟨L j,pos j,(the_same_regular_logarithmic_collar_supplies_the_exact_positive_half_product_and_its_closed_physical_levels (W j)).2⟩
  letI : T2Space D.Space :=
    the_same_physical_closed_regular_cuts_make_the_attachment_of_all_actual_finite_angular_faces_hausdorff
      U L pos charts sep cut
  letI (j:J):SecondCountableTopology (Y j) :=
    ChartedSpace.secondCountable_of_sigmaCompact (ℝ×ℝ) (M:=Y j)
  letI (j:J):SecondCountableTopology (OriginalRegularFiniteWindow (Y j) (L j)) := inferInstance
  letI : SecondCountableTopology D.Space := D.secondCountableOfActualOldAndMarkedFiniteWindows
  letI : T2Space X := inferInstanceAs (T2Space (ActualSpinCompactHeightDouble b))
  letI : SecondCountableTopology (D.Space×ℝ) := inferInstance
  have inclusion : IsEmbedding (Subtype.val : X→D.Space×ℝ) := IsEmbedding.subtypeVal
  letI : SecondCountableTopology X := inclusion.secondCountableTopology
  letI : ChartedSpace SpaceModel X := A.actualSamePhysicalChartedSpace
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H:=SpaceModel) X
  letI : Nonempty X := ⟨actualSpinOriginalToCompactHeightDouble b bn (D.old (Classical.choice (inferInstance : Nonempty Q)))⟩
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩

#print axioms the_actual_regular_finite_double_supplies_its_own_hausdorff_countable_locally_compact_normal_and_sigma_compact_ambient_topology
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
