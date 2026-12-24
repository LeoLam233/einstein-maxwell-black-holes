import integration_tod3.SpinActualRestrictedSameSectionAndMass

/-! The scalar normalization is the restriction of the same
physical spin section. In particular, changing to the open
subatlas does not re-select the normalizing L² number. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinRegularization
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11700000

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem restrictPhysicalSection_commutes_same_real_multiplication
    (F : ActualC30RMarkedSpinLift A) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (b : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x) :
    F.restrictPhysicalSection U Uo (F.sectionRealMul b ψ)=
      (F.restrictOpenPhysical U Uo).sectionRealMul (b ∘ Subtype.val) (F.restrictPhysicalSection U Uo ψ) := by
  funext x
  let R := F.restrictOpenPhysical U Uo
  let p : WrittenChart (A.restrictOpen U Uo) x := ⟨x,(A.restrictOpen U Uo).memSource x⟩
  let h : x.val∈(A.chart x.val).source := A.memSource x.val
  let a : WrittenChart A x.val := ⟨x.val,h⟩
  apply (R.chartEquiv p).injective
  change R.read p (F.restrictPhysicalSection U Uo (F.sectionRealMul b ψ) x)=
    R.read p (R.sectionScale (b x.val) (F.restrictPhysicalSection U Uo ψ) x)
  calc
    _=F.read a (F.sectionScale (b x.val) ψ x.val) :=
      F.restrictPhysicalSection_reads_same_actual_frame U Uo (F.sectionRealMul b ψ) x x p.property
    _=b x.val • F.read a (ψ x.val) := F.read_sectionScale (b x.val) ψ a
    _=b x.val • R.read p (F.restrictPhysicalSection U Uo ψ x) :=
      congrArg (fun z : Spin=>b x.val • z)
        (F.restrictPhysicalSection_reads_same_actual_frame U Uo ψ x x p.property).symm
    _=_ := (R.read_sectionScale (b x.val) (F.restrictPhysicalSection U Uo ψ) p).symm

theorem restrictPhysicalSection_same_pointwise_regularizer
    (F : ActualC30RMarkedSpinLift A) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x) (x : U) :
    (F.restrictOpenPhysical U Uo).markedPhysicalSpinRegularizer (τ ∘ Subtype.val)
      (F.restrictPhysicalSection U Uo ψ) x=F.markedPhysicalSpinRegularizer τ ψ x.val := by
  unfold markedPhysicalSpinRegularizer
  rw [F.restrictPhysicalSection_same_squared_pointwise_norm U Uo ψ x]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]

theorem restrictPhysicalSection_same_normalized_growing_test
    (F : ActualC30RMarkedSpinLift A) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x)
    (m : AEStronglyMeasurable (fun x=>(F.actualGrowingCoreAmplitude τ ψ x)^2) (A.volume.restrict U)) :
    F.restrictPhysicalSection U Uo (F.actualGrowingCoreUnitSpinor (A.volume.restrict U) τ ψ)=
      (F.restrictOpenPhysical U Uo).actualGrowingCoreUnitSpinor (A.restrictOpen U Uo).volume
        (τ ∘ Subtype.val) (F.restrictPhysicalSection U Uo ψ) := by
  let R := F.restrictOpenPhysical U Uo
  let B := A.restrictOpen U Uo
  let z := F.restrictPhysicalSection U Uo ψ
  have γ : R.actualGrowingCoreRescale B.volume (τ ∘ Subtype.val) z=
      F.actualGrowingCoreRescale (A.volume.restrict U) τ ψ := by
    unfold actualGrowingCoreRescale
    rw [F.restrictPhysicalSection_same_growing_core_L2_mass U Uo τ ψ m]
  unfold actualGrowingCoreUnitSpinor
  simp only [F.restrictPhysicalSection_commutes_same_real_multiplication U Uo]
  change R.sectionRealMul (fun _=>F.actualGrowingCoreRescale (A.volume.restrict U) τ ψ)
      (F.restrictPhysicalSection U Uo (F.markedPhysicalNormalizedSpinor τ ψ))=
    R.sectionRealMul (fun _=>R.actualGrowingCoreRescale B.volume (τ ∘ Subtype.val) z)
      (R.markedPhysicalNormalizedSpinor (τ ∘ Subtype.val) z)
  rw [γ]
  congr 1
  unfold markedPhysicalNormalizedSpinor
  rw [F.restrictPhysicalSection_commutes_same_real_multiplication U Uo]
  apply congrArg (fun v=>R.sectionRealMul v z)
  funext x
  exact congrArg Inv.inv (F.restrictPhysicalSection_same_pointwise_regularizer U Uo τ ψ x).symm

#print axioms restrictPhysicalSection_commutes_same_real_multiplication
#print axioms restrictPhysicalSection_same_pointwise_regularizer
#print axioms restrictPhysicalSection_same_normalized_growing_test
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford
