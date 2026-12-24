import integration_tod3.SpinActualMarkedCompactSameAmplitude
import integration_tod3.SpinActualMarkedCompactAnnulusWitness

/-! On the same true connected half, the actual compact tests and
their two original small budgets force the smooth original spinor
itself to be zero, not just an abstract L² limit. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic
open scoped Topology ContDiff BigOperators NNReal Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] [PreconnectedSpace M]
  {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_same_compact_budgets_force_original_spinor_zero
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (ξ : ∀ x,F.PhysicalFiber x) (ξs : F.SmoothSection ξ)
    (ψs : ∀ n,F.SmoothSection (F.actualSquaredCutoffTest (D.markedCutoff n) ξ))
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (E Z : RestActualSpatialDivergenceField A)
    (sym : ∀ p y,y∈(A.chart p).target→∀ i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀ p y,y∈(A.chart p).target→∀ V : Tangent,V≠0→0<spinPhysicalQuadratic (A.metric p y) V)
    (U : Set M) (Uo : IsOpen U) (Une : U.Nonempty) (Ufin : A.volume U≠⊤) :
    let ψ := fun n=>F.actualSquaredCutoffTest (D.markedCutoff n) ξ
    let v := fun n=>F.markedPhysicalSpinRegularizer (D.markedRegularizer n) (ψ n)
    let r := fun n=>actualPhysicalTransportSquare (v n) E Z
    (∀ n,Integrable (r n) A.volume) →
    Tendsto (fun n=>∫ x,r n x ∂A.volume) atTop (𝓝 0) →
    (∀ n,IntegrableOn (fun x=>(v n x)^2) U A.volume) →
    Tendsto (fun n=>∫ x in U,(v n x)^2 ∂A.volume) atTop (𝓝 0) →
    ξ=F.realZero := by
  intro ψ v r rI rL vI vL
  let X := fun x=>F.squaredNorm (ξ x)
  have Uc : Continuous X := F.physical_squaredNorm_continuous_from_native_tests ξ
    (fun p a=>(ξs p a).continuousOn)
  have US : restActualSpatialWrittenSmooth A X := F.actual_marked_norm_smooth_square ξ ξs
  have E₀ (p : M) (i : Ix3) :
      ContinuousOn (fun y=>actualPhysicalTransportNativeEPlus E Z p y i) (A.chart p).target :=
    actual_physicalTransportNativeEPlus_continuous_on E Z p i (sym p) (pos p)
  have D₀ := D.actual_same_compact_tests_recover_squared_amplitude_equation
    F ξ ξs ψs inverse E Z sym pos rI rL
  obtain ⟨x,_,hx⟩ := D.actual_compact_annulus_mass_zero_gives_same_spinor_zero F ξ ξs U Uo Une Ufin vI vL
  have Xz := actual_physical_smooth_square_amplitude_zero_propagates A X Uc
    (fun x=>F.actual_marked_squaredNorm_nonnegative (ξ x)) US
    (actualPhysicalTransportNativeEPlus E Z) E₀ sym pos D₀ x hx
  funext y
  let p : ActualC30RMarkedSpinLift.WrittenChart A y := ⟨y,A.memSource y⟩
  have H : sqSpin (F.read p (ξ y))=0 :=
    (F.squaredNorm_same_true_frame p (ξ y)).symm.trans (Xz y)
  have Q := actual_sqSpin_zero_forces_zero H
  calc
    ξ y=F.write p (F.read p (ξ y)) := (F.write_read_in_own_chart p (ξ y)).symm
    _=F.write p (F.read p (F.realZero y)) := by rw [Q,F.read_realZero]
    _=F.realZero y := F.write_read_in_own_chart p (F.realZero y)

#print axioms ActualSpinEndHeightCover.actual_same_compact_budgets_force_original_spinor_zero
end
end EMClassification.Tod3.SpinEnd