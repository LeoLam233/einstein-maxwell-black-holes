import integration_tod3.SpinActualGrowingRegularizedSource

/-! The original growing source is a continuous scalar of the
same physical spinor, regularizer, curvature and Dirac readout.
This is independent of its already tested L¹ bound. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak RestHarmonic SpinRegularization SwitchedFlux
open scoped Topology ContDiff BigOperators NNReal Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000

theorem ActualC30RMarkedSpinLift.actual_growing_source_is_same_continuous_physical_scalar
    {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}
    (F : ActualC30RMarkedSpinLift A) (τ R : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x)
    (Ψ : F.SmoothSection ψ) (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (Rc : Continuous R) (τC : Continuous τ) (τS : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x) :
    Continuous (F.markedSameSpinBookSource τ R ψ) := by
  have H : F.actualSquaredCutoffTest (fun _=>1) ψ=ψ := by
    funext x
    unfold ActualC30RMarkedSpinLift.actualSquaredCutoffTest
    simp only [one_pow]
    let i : ActualC30RMarkedSpinLift.WrittenChart A x := ⟨x,A.memSource x⟩
    apply (F.chartEquiv i).injective
    change F.read i (F.sectionScale (1:ℝ) ψ x)=F.read i (ψ x)
    rw [F.read_sectionScale,one_smul]
  have E : F.markedSameSpinBookSource τ R ψ=ActualC30RFullCutoff.source F (fun _=>1) τ R ψ := by
    funext x
    unfold ActualC30RFullCutoff.source ActualC30RMarkedSpinLift.markedSameSpinBookSource
    rw [H]
  rw [E]
  exact ActualC30RFullCutoff.source_continuous_same_physical_fields F (fun _=>1) τ R ψ smooth Rc τC τS τ₀
    (H.symm ▸ Ψ)

#print axioms ActualC30RMarkedSpinLift.actual_growing_source_is_same_continuous_physical_scalar
end
end EMClassification.Tod3.SpinEnd