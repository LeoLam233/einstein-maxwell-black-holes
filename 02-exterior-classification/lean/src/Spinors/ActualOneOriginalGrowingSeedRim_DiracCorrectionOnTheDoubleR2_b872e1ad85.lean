import integration_tod3.SpinActualTheOriginalOrderDoubleDiracAndPhysicalMaxwellGrowingFluxIsZeroOnEveryOriginalAndReflectionEndForEachActualCompactCorrection
import integration_tod3.SpinActualCompactCorrectionsLeaveTheCompleteOriginalDiracAndMaxwellEndFluxUnchangedOnEveryMarkedTail

/-!
The seed cancellation is a statement about the original half current.
It survives all of the compact corrections on the smooth double, even
though there is no smooth Maxwell field on the double to which the
one-sided cut-off formula could be applied.
-/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization SpinWeak RestHarmonic SwitchedFlux PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_spin_only_the_same_fibre_germ_and_physical_Dirac_read_are_needed_for_the_entire_spin_height_current
    (F : ActualC30RMarkedSpinLift A) (τ h : M→ℝ)
    (τs : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τp : ∀ x,0<τ x)
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (ψ ξ : ∀ x,F.PhysicalFiber x) (S : F.SmoothSection ψ) (V : F.SmoothSection ξ) (x : M)
    (same : ∀ᶠ z in 𝓝 x, ψ z=ξ z) (dir : F.physicalDirac ψ x=F.physicalDirac ξ x) :
    F.markedPhysicalSpinRegularizer τ ψ x=F.markedPhysicalSpinRegularizer τ ξ x ∧
    (F.markedSpinEnergyDivergenceField τ ψ τs τp S sm sym).pairing h x=
      (F.markedSpinEnergyDivergenceField τ ξ τs τp V sm sym).pairing h x := by
  let p := A.chart x
  let y := p x
  have yt : y∈p.target := p.map_source (A.memSource x)
  have xy : p.symm y=x := p.left_inv (A.memSource x)
  have lim : Tendsto p.symm (𝓝 y) (𝓝 x) := xy ▸ p.continuousAt_symm yt
  have wij : F.writtenSection ψ x=ᶠ[𝓝 y] F.writtenSection ξ x := by
    filter_upwards [p.open_target.eventually_mem yt,lim.eventually same] with z hz hi
    unfold ActualC30RMarkedSpinLift.writtenSection
    rw [dite_eq_left hz,dite_eq_left hz,hi]
  have dij : F.chartDirac x (F.writtenSection ψ x) y=F.chartDirac x (F.writtenSection ξ x) y := by
    rw [←F.physicalDirac_writtenSection_is_actual_written_operator ψ sm (F.smooth_is_C1 S) x yt,
      ←F.physicalDirac_writtenSection_is_actual_written_operator ξ sm (F.smooth_is_C1 V) x yt]
    unfold ActualC30RMarkedSpinLift.writtenSection
    rw [dite_eq_left yt,dite_eq_left yt,show F.physicalDirac ψ (p.symm y)=F.physicalDirac ξ (p.symm y) by rw [xy]; exact dir]
  have grad : F.markedNormCoordinateGradient ψ x y=F.markedNormCoordinateGradient ξ x y := by
    rw [F.markedNormCoordinateGradient_true_inverse_metric_read ψ S x yt,F.markedNormCoordinateGradient_true_inverse_metric_read ξ V x yt]
    have g : (fun z=>sqSpin (F.writtenSection ψ x z))=ᶠ[𝓝 y](fun z=>sqSpin (F.writtenSection ξ x z)) := wij.fun_comp sqSpin
    have r : normCutSpatialPartial (fun z=>sqSpin (F.writtenSection ψ x z)) y=
        normCutSpatialPartial (fun z=>sqSpin (F.writtenSection ξ x z)) y := by
      unfold normCutSpatialPartial
      rw [g.fderiv_eq]
    rw [r]
  have cur : F.markedDiracBilinearCurrent ψ x y=F.markedDiracBilinearCurrent ξ x y := by
    funext i
    simp only [ActualC30RMarkedSpinLift.markedDiracBilinearCurrent,dij,wij.eq_of_nhds]
  have fEq : F.markedPhysicalSpinRegularizer τ ψ x=F.markedPhysicalSpinRegularizer τ ξ x := by
    unfold ActualC30RMarkedSpinLift.markedPhysicalSpinRegularizer
    have h₀ : ψ x=ξ x := Filter.Eventually.self_of_nhds (p:=fun z=>ψ z=ξ z) same
    rw [h₀]
  have v : F.markedSpinEnergyVector τ ψ x y=F.markedSpinEnergyVector τ ξ x y := by
    unfold ActualC30RMarkedSpinLift.markedSpinEnergyVector
    rw [show (A.chart x).symm y=x from xy,fEq,grad,cur]
  refine ⟨fEq,?_⟩
  unfold RestActualSpatialDivergenceField.pairing
  change (fderiv ℝ (h ∘ p.symm) y) (F.markedSpinEnergyVector τ ψ x y)=
    (fderiv ℝ (h ∘ p.symm) y) (F.markedSpinEnergyVector τ ξ x y)
  rw [v]

def actualOneNativeDiagonalGrowingRim
    (F : ActualC30RMarkedSpinLift A) (τ t h : M→ℝ) (E Z : M→SpaceModel)
    (τs : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τp : ∀ x,0<τ x)
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (ψ : ∀ x,F.PhysicalFiber x) (S : F.SmoothSection ψ) (x : M) : ℝ :=
  pairedNormalFlux ((F.markedPhysicalSpinRegularizer τ ψ x)^2) 0 (t x)
    (actualDoubleSwitchedPairing (A:=A) E h x) (actualDoubleSwitchedPairing (A:=A) Z h x)-
      (F.markedSpinEnergyDivergenceField τ ψ τs τp S sm sym).pairing h x

variable {I : Type*} [Fintype I] [ChartedSpace SpaceModel M]

theorem ActualSpinEndHeightCover.actual_any_compact_correction_preserves_the_entire_original_diagonal_rim_on_every_true_marked_tail
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A) (τ t : M→ℝ) (E Z : M→SpaceModel)
    (τs : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τp : ∀ x,0<τ x)
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (ψ η : ∀ x,F.PhysicalFiber x) (S : F.SmoothSection ψ) (V : F.SmoothSection η)
    (W : F.SmoothSection (F.sectionAdd ψ η)) (K : IsCompact (F.sectionSupport η)) (i : I) :
    actualOneNativeDiagonalGrowingRim F τ t D.height E Z τs τp sm sym (F.sectionAdd ψ η) W
      =ᶠ[D.markedEndFilter i]actualOneNativeDiagonalGrowingRim F τ t D.height E Z τs τp sm sym ψ S := by
  obtain ⟨R,b⟩ := (K.image D.height_smooth.continuous).bddAbove
  have high : ∀ᶠ x in D.markedEndFilter i,R<D.height x :=
    (actual_spin_the_true_total_height_escapes_on_each_individual_original_end D i).eventually_gt_atTop _
  filter_upwards [high] with x hx
  have off : x∉F.sectionSupport η := fun H=>not_lt_of_ge (b ⟨x,H,rfl⟩) hx
  have n : ∀ᶠ z in 𝓝 x,z∈(F.sectionSupport η)ᶜ :=
    (isOpen_compl_iff.mpr isClosed_closure).eventually_mem off
  obtain ⟨a,j⟩ := actual_spin_only_the_same_fibre_germ_and_physical_Dirac_read_are_needed_for_the_entire_spin_height_current
    F τ D.height τs τp sm sym (F.sectionAdd ψ η) ψ W S x
      (n.mono fun _ hz=>actual_marked_sectionAdd_agrees_off_real_compact_correction F ψ η hz)
      (actual_marked_corrected_growth_same_far_dirac_fibre F ψ η S V off)
  unfold actualOneNativeDiagonalGrowingRim
  rw [a,j]

theorem ActualSpinEndHeightCover.actual_a_compact_correction_of_an_original_supported_seed_pays_the_exact_growing_double_rim_in_original_order
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A) (U : Set M) (ρ : M→M)
    (maps : ∀ x∈U,ρ x∉U) (height : ∀ x∈U,D.height (ρ x)=D.height x)
    (τ t : M→ℝ) (tR : ∀ x∈U,t x≤1) (E Z : M→SpaceModel)
    (τe : ∀ x∈U,τ (ρ x)=τ x) (τlim : ∀ i,Tendsto τ (D.markedEndFilter i) (𝓝 0))
    (τs : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τp : ∀ x,0<τ x)
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (ψ η : ∀ x,F.PhysicalFiber x) (S : F.SmoothSection ψ) (V : F.SmoothSection η)
    (W : F.SmoothSection (F.sectionAdd ψ η)) (K : IsCompact (F.sectionSupport η)) (supp : F.sectionSupport ψ⊆U)
    (i : I) (side : (∀ᶠ x in D.markedEndFilter i,x∈U) ∨ (∀ᶠ x in D.markedEndFilter i,x∉U))
    (C : ℝ) (cb : ∀ᶠ x in D.markedEndFilter i,x∈U→
      |actualDoubleSwitchedPairing (A:=A) E D.height x|≤C ∧ |actualDoubleSwitchedPairing (A:=A) Z D.height x|≤C)
    (rim : (∀ᶠ x in D.markedEndFilter i,x∈U)→
      Tendsto (actualOneNativeDiagonalGrowingRim F τ t D.height E Z τs τp sm sym ψ S) (D.markedEndFilter i) (𝓝 0)) :
    let f := F.markedPhysicalSpinRegularizer τ (F.sectionAdd ψ η)
    let J := F.markedSpinEnergyDivergenceField τ (F.sectionAdd ψ η) τs τp W sm sym
    let j := actualSpinPhysicalOriginalHalfSwitchedCurrent U ρ false f t E Z
    Tendsto (actualDoubleCutoffSpinSwitchDifference j J D.height) (D.markedEndFilter i) (𝓝 0) := by
  intro f J j
  apply actual_spin_a_physical_test_supported_in_the_original_side_and_a_compact_set_has_no_growing_copy_and_pays_the_true_folded_rim_at_each_marked_end
    D F U ρ maps height t tR E Z τ τe τlim τs τp sm sym (F.sectionAdd ψ η) W
      (F.sectionSupport η) K
      (actual_spin_the_corrected_growing_spinor_has_its_entire_support_in_the_original_side_plus_its_actual_compact_correction F U ψ η supp)
      i side C cb
  intro h
  exact (rim h).congr'
    (D.actual_any_compact_correction_preserves_the_entire_original_diagonal_rim_on_every_true_marked_tail F τ t E Z τs τp sm sym ψ η S V W K i).symm

#print axioms actual_spin_only_the_same_fibre_germ_and_physical_Dirac_read_are_needed_for_the_entire_spin_height_current
#print axioms ActualSpinEndHeightCover.actual_any_compact_correction_preserves_the_entire_original_diagonal_rim_on_every_true_marked_tail
#print axioms ActualSpinEndHeightCover.actual_a_compact_correction_of_an_original_supported_seed_pays_the_exact_growing_double_rim_in_original_order
end
end EMClassification.Tod3.SpinEnd
