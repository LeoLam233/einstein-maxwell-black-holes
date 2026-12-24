import integration_tod3.SpinActualTheTwoGenuineOrdersOfTheCompactFoldedMaxwellCurrentVanishOnEveryPhysicalEndWithoutAnyMaxwellReflectionLaw
import integration_tod3.SpinActualDoubleFoldedDiracDensity

/-! Every annihilator probe uses the literal chi_T² ξ and the same
regularizer as its physical Dirac source. Its own compact support,
the genuine even height and the original E★/Z end bounds pay all
folded rim limits. No separate family of cutoff test sections. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [T2Space M] [LocallyCompactSpace M] {A : ActualSpatialMetricAtlas M}

omit [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [T2Space M] [LocallyCompactSpace M] in
theorem ActualSpinEndHeightCover.actual_literal_cutoff_and_its_own_regularizer_preserve_the_genuine_even_height
    (D : ActualSpinEndHeightCover M I) (ρ : M→M) (U : Set M)
    (height : ∀ x∈U,D.height (ρ x)=D.height x) :
    (∀ n x,x∈U→D.markedCutoff n (ρ x)=D.markedCutoff n x) ∧
    (∀ n x,x∈U→D.markedRegularizer n (ρ x)=D.markedRegularizer n x) ∧
    ∀ n i,Tendsto (D.markedRegularizer n) (D.markedEndFilter i) (𝓝 0) := by
  refine ⟨fun n x hx=>congrArg (actualSpinSmoothTailCutoff (actualC30RSpinCutoffScale n)) (height x hx),?_,?_⟩
  · intro n x hx
    unfold ActualSpinEndHeightCover.markedRegularizer ActualSpinEndHeightCover.markedWeight
    simp only [height x hx]
  · intro n i
    have E : D.markedRegularizer n=actualOriginalGrowingTau D (n+2) := by
      funext x
      norm_num [ActualSpinEndHeightCover.markedRegularizer,actualC30RSpinCutoffScale,actualOriginalGrowingTau,
        actualOriginalGrowingEpsilon,Nat.cast_add,add_assoc]
    rw [E]
    exact actual_spin_the_regularization_of_the_true_end_height_vanishes_at_every_original_infinite_face D i (n+2)

omit [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [T2Space M] [LocallyCompactSpace M] in
theorem ActualSpinEndHeightCover.actual_the_one_compact_annihilator_family_pays_both_original_side_current_rims_on_every_true_end
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀ p y,y∈(A.chart p).target→∀ i j,A.metric p y i j=A.metric p y j i)
    (U : Set M) (ρ : M→M) (even : ∀ x∈U,D.height (ρ x)=D.height x)
    (t : M→ℝ) (tR : ∀ x∈U,0≤t x ∧ t x≤1) (E Z : M→SpaceModel)
    (bounded : ∀ i,∃ C : ℝ,0≤C ∧ ∀ᶠ x in D.markedEndFilter i,x∈U→
      |actualDoubleSwitchedPairing (A:=A) E D.height x|≤C ∧ |actualDoubleSwitchedPairing (A:=A) Z D.height x|≤C)
    (ξ : ∀ x,F.PhysicalFiber x) (ξs : F.SmoothSection ξ)
    (Ψ : ∀ n,F.SmoothSection (F.actualSquaredCutoffTest (D.markedCutoff n) ξ)) :
    let ψ := fun n=>F.actualSquaredCutoffTest (D.markedCutoff n) ξ
    let v := fun n=>F.markedPhysicalSpinRegularizer (D.markedRegularizer n) (ψ n)
    let J := D.actualCompactSourceSpinCurrent F ξ Ψ inverse sm sym
    let j := fun k n=>actualSpinPhysicalOriginalHalfSwitchedCurrent U ρ k (v n) t E Z
    ∀ k n i,Tendsto (actualDoubleCutoffSpinSwitchDifference (j k n) (J n) D.height) (D.markedEndFilter i) (𝓝 0) := by
  intro ψ v J j k n i
  obtain ⟨_,re,rz⟩ := D.actual_literal_cutoff_and_its_own_regularizer_preserve_the_genuine_even_height ρ U even
  have cut₁ : 1≤actualC30RSpinCutoffScale n := by
    unfold actualC30RSpinCutoffScale
    have nn : 0≤(n:ℝ) := Nat.cast_nonneg n
    linarith only [nn]
  obtain ⟨χs,χk,_⟩ := D.actual_cutoffs_with_original_support (actualC30RSpinCutoffScale n) cut₁
  have χ : ContMDiff CutModel RModel ∞ (D.markedCutoff n) := χs
  have K : IsCompact (F.sectionSupport (ψ n)) :=
    (F.actual_squaredCutoffTest_smooth_compact (D.markedCutoff n) ξ
      (actual_smooth_physical_scalar_reads_native inverse χ) χk ξs).2
  exact actual_spin_both_real_folded_current_orders_of_every_compact_spin_test_have_zero_rim_on_every_marked_end_from_just_the_original_side_fields
    D F U ρ even t tR E Z bounded (D.markedRegularizer n) (re n) (rz n)
    (fun p=>contDiffOn_const.mul ((D.markedWeight_written_smooth inverse) p))
    (D.actual_markedRegularizer_positive n) sm (fun p y hy=>Matrix.ext (fun a b=>sym p y hy b a))
    (ψ n) (Ψ n) K i k

#print axioms ActualSpinEndHeightCover.actual_literal_cutoff_and_its_own_regularizer_preserve_the_genuine_even_height
#print axioms ActualSpinEndHeightCover.actual_the_one_compact_annihilator_family_pays_both_original_side_current_rims_on_every_true_end
end
end EMClassification.Tod3.SpinEnd
