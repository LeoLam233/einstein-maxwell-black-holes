import integration_tod3.SpinActualTheCanonicalCrossingGermNeedsAgreementOnlyInsideItsOneGenuineShrinkingPhysicalRoom
import integration_tod3.PairedFluxActualPhysicalBookSwitch

/-! A fixed true inward patch represents the threshold, E★ and Z
once. Multiplying those representatives by the two actual spin
amplitudes produces every switched branch for either comparison order.
The room and its physical Maxwell representatives do not depend on
the cutoff, and no fields are constructed on the reflected chart. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford RestHarmonic
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_fixed_inward_room_preserves_the_same_scalar_smoothness_under_the_genuine_open_restriction
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (f : M→ℝ)
    (fs : restActualSpatialWrittenSmooth A f) :
    restActualSpatialWrittenSmooth (A.restrictOpen U Uo) (f ∘ Subtype.val) := by
  intro p
  have h : (A.restrictOpenChart U Uo p).target⊆(A.chart p.val).target := by
    rw [A.restrictOpenChart_target U Uo p]
    exact inter_subset_left
  exact ((fs p.val).mono h).congr (fun y hy=>congrArg f (A.restrictOpenChart_inv_apply U Uo p y hy))

theorem actual_native_inward_spatial_vector_pull_commutes_with_its_actual_scalar_factor
    (F : SpaceModel→SpaceModel) (a : SpaceModel→ℝ) (V : SpaceModel→Tangent)
    (y : SpaceModel) :
    actualNativeSpatialVectorPull F (fun w=>a w • V w) y=
      a (F y) • actualNativeSpatialVectorPull F V y := by
  change ((actualSpatialJacobian F y)⁻¹).mulVec (a (F y) • V (F y))=
    a (F y) • ((actualSpatialJacobian F y)⁻¹).mulVec (V (F y))
  rw [Matrix.mulVec_smul]

theorem actual_native_inward_raw_Maxwell_representatives_and_same_smooth_scalar_amplitudes_supply_all_four_test_current_branches
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (p : M)
    (V : Set SpaceModel) (Vp : V⊆(A.chart p).target)
    (v w t : M→ℝ) (vs : restActualSpatialWrittenSmooth A v) (ws : restActualSpatialWrittenSmooth A w)
    (ts : restActualSpatialWrittenSmooth (A.restrictOpen U Uo) (t ∘ Subtype.val))
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (t₀ : SpaceModel→ℝ) (E₀ Z₀ : SpaceModel→Tangent)
    (tS : ContDiffOn ℝ ∞ t₀ V)
    (eS : ∀ i,ContDiffOn ℝ ∞ (fun y=>E₀ y i) V)
    (zS : ∀ i,ContDiffOn ℝ ∞ (fun y=>Z₀ y i) V)
    (sym : ∀ p y,y∈((A.restrictOpen U Uo).chart p).target→
      ((A.restrictOpen U Uo).metric p y).transpose=(A.restrictOpen U Uo).metric p y)
    (tr : ∀ p q x,x∈((A.restrictOpen U Uo).chart p).source∩((A.restrictOpen U Uo).chart q).source→
      ContDiffAt ℝ 2 ((A.restrictOpen U Uo).transition p q) ((A.restrictOpen U Uo).chart p x)) :
    let C := A.restrictOpen U Uo
    let V₁ := v ∘ (A.chart p).symm
    let V₂ := w ∘ (A.chart p).symm
    let a := actualPairedSwitchA V₁ V₂
    let b := actualPairedSwitchB V₁ V₂ t₀
    let L := fun y=>(2:ℝ) • E₀ y
    let J := fun y=>(-actualPairedSwitchW V₁ V₂ y) • Z₀ y
    let W := actualPairedWrittenPhysicalSwitch (v ∘ Subtype.val) (w ∘ Subtype.val) (t ∘ Subtype.val)
      (actual_fixed_inward_room_preserves_the_same_scalar_smoothness_under_the_genuine_open_restriction U Uo v vs)
      (actual_fixed_inward_room_preserves_the_same_scalar_smoothness_under_the_genuine_open_restriction U Uo w ws) ts E Z sym tr
    (∀ (x : U) (y : SpaceModel),y∈(C.chart x).target→
      let F := A.transition x.val p
      (A.chart x.val).symm y∈(A.chart p).source→F y∈V→
        t₀ (F y)=t ((C.chart x).symm y).val ∧
        actualNativeSpatialVectorPull F E₀ y=(fun i=>E.vector x y i) ∧
        actualNativeSpatialVectorPull F Z₀ y=(fun i=>Z.vector x y i)) →
    ContDiffOn ℝ ∞ a V ∧ ContDiffOn ℝ ∞ b V ∧
      (∀ i,ContDiffOn ℝ ∞ (fun y=>L y i) V) ∧
      (∀ i,ContDiffOn ℝ ∞ (fun y=>J y i) V) ∧
      ∀ (x : U) (y : SpaceModel),y∈(C.chart x).target→
        let F := A.transition x.val p
        (A.chart x.val).symm y∈(A.chart p).source→F y∈V→
          a (F y)=W.left x y ∧ b (F y)=W.right x y ∧
          actualNativeSpatialVectorPull F L y=W.E x y ∧ actualNativeSpatialVectorPull F J y=W.J x y := by
  intro C V₁ V₂ a b L J W own
  have v₁ := (vs p).mono Vp
  have v₂ := (ws p).mono Vp
  refine ⟨(v₁.pow 2).sub (v₂.pow 2),tS.mul ((v₁.pow 2).add (v₂.pow 2)),
    (fun i=>contDiffOn_const.mul (eS i)),
    (fun i=>(((v₁.pow 2).add (v₂.pow 2)).neg).mul (zS i)),?_⟩
  intro x y hy F hp hv
  have xy : ((C.chart x).symm y).val=(A.chart x.val).symm y :=
    A.restrictOpenChart_inv_apply U Uo x y hy
  have pr : (A.chart p).symm (F y)=((C.chart x).symm y).val := by
    change (A.chart p).symm (A.chart p ((A.chart x.val).symm y))=_
    rw [(A.chart p).left_inv hp,xy]
  obtain ⟨tE,eE,zE⟩ := own x y hy hp hv
  have vp : V₁ (F y)=v ((C.chart x).symm y).val := congrArg v pr
  have wp : V₂ (F y)=w ((C.chart x).symm y).val := congrArg w pr
  have wt : actualPairedSwitchW V₁ V₂ (F y)=v ((C.chart x).symm y).val^2+w ((C.chart x).symm y).val^2 := by
    unfold actualPairedSwitchW
    rw [vp,wp]
  refine ⟨?_,?_,?_,?_⟩
  · change V₁ (F y)^2-V₂ (F y)^2=
      v ((C.chart x).symm y).val^2-w ((C.chart x).symm y).val^2
    rw [vp,wp]
  · change t₀ (F y)*(V₁ (F y)^2+V₂ (F y)^2)=
      t ((C.chart x).symm y).val*(v ((C.chart x).symm y).val^2+w ((C.chart x).symm y).val^2)
    rw [tE,vp,wp]
  · change actualNativeSpatialVectorPull F (fun a=>(2:ℝ) • E₀ a) y=
      (2:ℝ) • (fun i=>E.vector x y i)
    rw [actual_native_inward_spatial_vector_pull_commutes_with_its_actual_scalar_factor F (fun _=>2),eE]
  · change actualNativeSpatialVectorPull F (fun a=>(-actualPairedSwitchW V₁ V₂ a) • Z₀ a) y=
      (-(v ((C.chart x).symm y).val^2+w ((C.chart x).symm y).val^2)) • (fun i=>Z.vector x y i)
    rw [actual_native_inward_spatial_vector_pull_commutes_with_its_actual_scalar_factor,zE,wt]

#print axioms actual_native_inward_raw_Maxwell_representatives_and_same_smooth_scalar_amplitudes_supply_all_four_test_current_branches
end
end EMClassification.Tod3.SwitchedFlux

