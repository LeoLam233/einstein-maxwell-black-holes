import integration_tod3.SpinActualTheOneNativeWrittenFieldOnTheGenuineOpenHalfAutomaticallyPaysAllInteriorWindowsOnTheSamePhysicalAtlas
import integration_tod3.SpinActualTheTwoGenuineOrdersOfTheCompactFoldedMaxwellCurrentVanishOnEveryPhysicalEndWithoutAnyMaxwellReflectionLaw
import integration_tod3.PairedFluxActualPhysicalBookSwitch
import integration_tod3.PairedFluxActualOriginalSwitchBorel

/-! The interior density needed by the original-side weak law is not supplied
independently of the physical two-order current. It is the explicit extension
by zero of the canonical written divergence on the actual original half. Both
orders use the same Maxwell vectors and the two original/reflected values of
the same one regularized spinor. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SwitchedFlux RestHarmonic
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem actual_spin_the_canonical_interior_switched_densities_for_both_orders_use_only_the_one_original_maxwell_book
    (A : ActualSpatialMetricAtlas M) (F : ActualC30RMarkedSpinLift A)
    (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (ρ : M→M) (v t : M→ℝ) (E Z : M→SpaceModel) :
    let C := A.restrictOpen U Uo
    let u := fun (k : Bool) (x : U)=>if k then v (ρ x.val) else v x.val
    let w := fun (k : Bool) (x : U)=>if k then v x.val else v (ρ x.val)
    let h := fun x : U=>t x.val
    ∀ (vs : ∀ k,restActualSpatialWrittenSmooth C (u k))
      (ws : ∀ k,restActualSpatialWrittenSmooth C (w k))
      (ts : restActualSpatialWrittenSmooth C h)
      (e z : RestActualSpatialDivergenceField C)
      (_er : ∀ x : U,e.vector x (C.chart x x)=E x.val)
      (_zr : ∀ x : U,z.vector x (C.chart x x)=Z x.val)
      (tr : ∀ p q x,x∈(C.chart p).source∩(C.chart q).source→
        ContDiffAt ℝ 2 (C.transition p q) (C.chart p x)),
    let sy : ∀ p y,y∈(C.chart p).target→(C.metric p y).transpose=C.metric p y :=
      fun p y hy=>by
        have sub : (C.chart p).target⊆(A.chart p.val).target := by
          change (A.restrictOpenChart U Uo p).target⊆_
          rw [A.restrictOpenChart_target]
          exact inter_subset_left
        have g := F.coframeMetric p.val y (sub hy)
        change (A.metric p.val y).transpose=A.metric p.val y
        rw [←g,Matrix.transpose_mul,Matrix.transpose_transpose]
    let W := fun k=>actualPairedWrittenPhysicalSwitch (u k) (w k) h (vs k) (ws k) ts e z sy tr
    ∃ d : Bool→M→ℝ,
      (∀ k,Measurable (d k)) ∧ (∀ k x,x∉U→d k x=0) ∧
      (∀ k (x : U),d k x.val=(W k).readIntrinsic x) ∧
      ∀ k p,p∈U→Nonempty (ActualOriginalInteriorSwitchWindow A (d k)
        (actualSpinPhysicalOriginalHalfSwitchedCurrent U ρ k v t E Z) p) := by
  classical
  intro C u w h vs ws ts e z er zr tr sy W
  let d : Bool→M→ℝ := fun k=>actualOriginalHalfScalarZeroExtension U (W k).readIntrinsic
  have own (k : Bool) (x : U) : d k x.val=(W k).readIntrinsic x := by
    dsimp only [d,actualOriginalHalfScalarZeroExtension]
    rw [dite_eq_left x.property]
  refine ⟨d,?_,?_,own,?_⟩
  · intro k
    exact actual_original_half_scalar_zero_extension_measurable U Uo.measurableSet _
      (W k).actual_readIntrinsic_is_same_physical_Borel
  · intro k x off
    exact dite_eq_right off
  · intro k p hp
    refine ⟨actual_original_one_coherent_written_field_builds_an_interior_window
      A F U Uo (W k) (d k) (actualSpinPhysicalOriginalHalfSwitchedCurrent U ρ k v t E Z) (own k) ?_ p hp⟩
    intro X i
    let y := C.chart X X
    have xy : (C.chart X).symm y=X := (C.chart X).left_inv (C.memSource X)
    have L : (W k).left X y=u k X^2-w k X^2 := by
      change u k ((C.chart X).symm y)^2-w k ((C.chart X).symm y)^2=_
      rw [xy]
    have R : (W k).right X y=h X*(u k X^2+w k X^2) := by
      change h ((C.chart X).symm y)*(u k ((C.chart X).symm y)^2+w k ((C.chart X).symm y)^2)=_
      rw [xy]
    have V : (W k).E X y i=2*(E X.val) i := by
      change 2*(e.vector X y) i=_
      rw [er X]
    have J : (W k).J X y i=-(u k X^2+w k X^2)*(Z X.val) i := by
      change -(u k ((C.chart X).symm y)^2+w k ((C.chart X).symm y)^2)*(z.vector X y) i=_
      rw [xy,zr X]
    let m := max (u k X^2-w k X^2) (h X*(u k X^2+w k X^2))
    let a := u k X^2+w k X^2
    have read : (actualSpinPhysicalOriginalHalfSwitchedCurrent U ρ k v t E Z X.val) i=
        (2*m)*(E X.val) i-a*(Z X.val) i := by
      rw [actualSpinPhysicalOriginalHalfSwitchedCurrent,ite_eq_left X.property]
      change restActualSpatialAxisRead i ((2*m) • E X.val-a • Z X.val)=_
      have ev : restActualSpatialAxisRead i (E X.val)=(E X.val) i := rfl
      have zv : restActualSpatialAxisRead i (Z X.val)=(Z X.val) i := rfl
      simp only [map_sub,map_smul,smul_eq_mul,ev,zv]
    change (actualSpinPhysicalOriginalHalfSwitchedCurrent U ρ k v t E Z X.val) i=
      actualNativeSwitchVector ((W k).left X) ((W k).right X) ((W k).E X) ((W k).J X) y i
    rw [read]
    simp only [actualNativeSwitchVector,Pi.add_apply,Pi.smul_apply,smul_eq_mul,L,R,V,J]
    dsimp only [m,a]
    ring

#print axioms actual_spin_the_canonical_interior_switched_densities_for_both_orders_use_only_the_one_original_maxwell_book
end
end EMClassification.Tod3.SpinEnd
