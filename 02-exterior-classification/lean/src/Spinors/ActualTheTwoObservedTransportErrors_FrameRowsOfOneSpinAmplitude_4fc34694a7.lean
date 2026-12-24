import integration_tod3.SpinActualPhysicalScalarTransportResidual
import integration_tod3.SpinActualOneSidedTrueCompactSequence
import integration_tod3.PairedFluxActualOriginalSwitchBorel
import integration_tod3.SpinActualFoldedCompactPairLedger
import integration_tod3.SpinActualRestrictedPhysicalLift

/-! The transport residual used for the approaching Dirac sequence
is exactly the one bounded by the scalar paired Gauss inequality.
For the copy slot it is evaluated at the reflected event, but its
calculation and its Maxwell vector both stay in the true original
open half. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry RestHarmonic SpinClifford SpinWeak SwitchedFlux
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6800000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem ActualUnreflectedPhysicalPairedGeometry.actual_the_one_original_EPlus_in_the_Gauss_frame_is_exactly_the_native_observer
    {t R : M→ℝ} {E Z : RestActualSpatialDivergenceField A}
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z) (x : M)
    (sym : ∀ i j,A.metric x (A.chart x x) i j=A.metric x (A.chart x x) j i)
    (pos : ∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric x (A.chart x x)) w) :
    actualPhysicalTransportNativeEPlus E Z x (A.chart x x)=EPlus (G.S x) (G.fE x) (G.X x) (G.b x) := by
  let y := A.chart x x
  let h := A.metric x y
  let a := EStar (G.S x) (G.fE x) (G.b x)
  let b := cross3 (G.X x) (G.S x).c
  let C := actualSpinCoframe h
  let F := actualSpinFrame h
  have O : C*F=1 := (actual_spin_coframe_dual_exact h sym pos).1
  change C.mulVec ((E.vector x y).ofLp-(1/2:ℝ) • (Z.vector x y).ofLp)=a-(1/2:ℝ) • b
  rw [G.electric x,G.rotation x,←Matrix.mulVec_smul,←Matrix.mulVec_sub,Matrix.mulVec_mulVec,O,Matrix.one_mulVec]

theorem actual_spin_both_observers_measure_at_the_exact_original_and_copy_events_the_same_two_true_local_Gauss_residuals
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (ρ : M≃ₜ M) (inv : ∀ x,ρ (ρ x)=x)
    {t R : U→ℝ} {E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo)}
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z) (f : M→ℝ)
    (rs : restActualSpatialWrittenSmooth (A.restrictOpen U Uo) (f ∘ Subtype.val))
    (ws : restActualSpatialWrittenSmooth (A.restrictOpen U Uo) ((f ∘ ρ) ∘ Subtype.val))
    (sy : ∀ p y,y∈(A.chart p).target→∀ i j,A.metric p y i j=A.metric p y j i)
    (po : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w) :
    let C := A.restrictOpen U Uo
    let η := fun k : Bool=>if k then ρ else Homeomorph.refl M
    let w := fun (k : Bool) (x : U)=>f (η k x.val)
    let r := fun k=>actualOriginalHalfScalarZeroExtension (η k ⁻¹' U)
      (fun x=>actualPhysicalTransportSquare (w k) E Z ⟨η k x.val,x.property⟩)
    ∀ k x (hx : x∈U),
      let X : U := ⟨x,hx⟩
      let y := C.chart X X
      r k (actualDoubleOrderedObserve ρ k x)=scalarGradError (w k X)
        (actualNativeFrameD (C.metric X) (w k ∘ (C.chart X).symm) y)
        (EPlus (G.S X) (G.fE X) (G.X X) (G.b X)) := by
  classical
  intro C η w r k x hx X y
  have ht : y∈(A.chart x).target := by
    have yy : y=A.chart x x := A.restrictOpenChart_apply U Uo X X
    rw [yy]
    exact (A.chart x).map_source (A.memSource x)
  have sx : ∀ i j,C.metric X y i j=C.metric X y j i := sy x y ht
  have px : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (C.metric X y) v := po x y ht
  have W : restActualSpatialWrittenSmooth C (w k) := by
    cases k
    · exact rs
    · exact ws
  have N := actual_physicalTransportSquare_from_native_frame (w k) W E Z X X (C.memSource X) sx px
  change actualPhysicalTransportSquare (w k) E Z X=sq3
    (2 • actualNativeFrameD (C.metric X) (w k ∘ (C.chart X).symm) y -
      w k X • actualPhysicalTransportNativeEPlus E Z X y) at N
  have EPlus_read : actualPhysicalTransportNativeEPlus E Z X y=
      EPlus (G.S X) (G.fE X) (G.X X) (G.b X) :=
    G.actual_the_one_original_EPlus_in_the_Gauss_frame_is_exactly_the_native_observer X sx px
  rw [EPlus_read] at N
  change actualPhysicalTransportSquare (w k) E Z X=scalarGradError (w k X)
    (actualNativeFrameD (C.metric X) (w k ∘ (C.chart X).symm) y)
    (EPlus (G.S X) (G.fE X) (G.X X) (G.b X)) at N
  have H : (η k) (actualDoubleOrderedObserve ρ k x)=x := by
    cases k
    · rfl
    · exact inv x
  have Zx : actualDoubleOrderedObserve ρ k x∈η k ⁻¹' U := by
    change (η k) (actualDoubleOrderedObserve ρ k x)∈U
    rwa [H]
  change actualOriginalHalfScalarZeroExtension (η k ⁻¹' U)
      (fun q=>actualPhysicalTransportSquare (w k) E Z ⟨η k q.val,q.property⟩)
      (actualDoubleOrderedObserve ρ k x)=_
  rw [actualOriginalHalfScalarZeroExtension,dite_eq_left Zx]
  exact (congrArg (actualPhysicalTransportSquare (w k) E Z) (Subtype.ext H)).trans N

#print axioms ActualUnreflectedPhysicalPairedGeometry.actual_the_one_original_EPlus_in_the_Gauss_frame_is_exactly_the_native_observer
#print axioms actual_spin_both_observers_measure_at_the_exact_original_and_copy_events_the_same_two_true_local_Gauss_residuals
end
end EMClassification.Tod3.SpinEnd
