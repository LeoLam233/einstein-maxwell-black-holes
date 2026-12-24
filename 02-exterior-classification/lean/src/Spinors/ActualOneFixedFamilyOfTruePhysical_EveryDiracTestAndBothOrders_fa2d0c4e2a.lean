import integration_tod3.SpinActualOneRepresentativeOfEachOriginalFieldPaysEveryTestDependentPairedBranchInTheSameInwardRoom

/-! Each real compact original side room stores E★, Z and the threshold
once. Every compact annihilator or growing spinor and either order
uses those same stored physical representatives and the same band.
Only the three scalar factors depending on that test are rebuilt. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford RestHarmonic
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12700000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

structure ActualFixedOriginalPhysicalInwardRoom (A : ActualSpatialMetricAtlas M)
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (t : M→ℝ)
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo)) (p : M) where
  band : Set M
  bandInside : band⊆U
  compactBand : Set SpaceModel
  room : Set SpaceModel
  compactness : IsCompact compactBand
  roomOpen : IsOpen room
  covered : compactBand⊆room
  insideTarget : room⊆(A.chart p).target
  registeredBand : ∀ x∈band,x∈(A.chart p).source ∧ A.chart p x∈compactBand
  threshold : SpaceModel→ℝ
  electric : SpaceModel→Tangent
  rotation : SpaceModel→Tangent
  smoothT : ContDiffOn ℝ ∞ threshold room
  smoothE : ∀ i,ContDiffOn ℝ ∞ (fun y=>electric y i) room
  smoothZ : ∀ i,ContDiffOn ℝ ∞ (fun y=>rotation y i) room
  originalRead : ∀ (x : U) (y : SpaceModel),y∈((A.restrictOpen U Uo).chart x).target→
    let F := A.transition x.val p
    (A.chart x.val).symm y∈(A.chart p).source→F y∈room→
      threshold (F y)=t (((A.restrictOpen U Uo).chart x).symm y).val ∧
      actualNativeSpatialVectorPull F electric y=(fun i=>E.vector x y i) ∧
      actualNativeSpatialVectorPull F rotation y=(fun i=>Z.vector x y i)

def ActualFixedOriginalPhysicalInwardRoom.actual_the_same_true_original_room_builds_the_canonical_crossing_trace_for_any_two_smooth_test_amplitudes
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (t : M→ℝ)
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo)) (p : M)
    (R : ActualFixedOriginalPhysicalInwardRoom A U Uo t E Z p)
    (v w : M→ℝ) (vs : restActualSpatialWrittenSmooth A v) (ws : restActualSpatialWrittenSmooth A w)
    (ts : restActualSpatialWrittenSmooth (A.restrictOpen U Uo) (t ∘ Subtype.val))
    (sym : ∀ q y,y∈(A.chart q).target→(A.metric q y).transpose=A.metric q y)
    (symU : ∀ q y,y∈((A.restrictOpen U Uo).chart q).target→
       ((A.restrictOpen U Uo).metric q y).transpose=(A.restrictOpen U Uo).metric q y)
    (trans : ∀ q y,y∈(A.chart q).source∩(A.chart p).source→
       ContDiffAt ℝ 2 (A.transition q p) (A.chart q y))
    (transU : ∀ p q x,x∈((A.restrictOpen U Uo).chart p).source∩((A.restrictOpen U Uo).chart q).source→
      ContDiffAt ℝ 2 ((A.restrictOpen U Uo).transition p q) ((A.restrictOpen U Uo).chart p x))
    (d : M→ℝ) (j : M→SpaceModel) :
    let C := A.restrictOpen U Uo
    let W := actualPairedWrittenPhysicalSwitch (v ∘ Subtype.val) (w ∘ Subtype.val) (t ∘ Subtype.val)
      (actual_fixed_inward_room_preserves_the_same_scalar_smoothness_under_the_genuine_open_restriction U Uo v vs)
      (actual_fixed_inward_room_preserves_the_same_scalar_smoothness_under_the_genuine_open_restriction U Uo w ws) ts E Z symU transU
    (∀ x : U,d x.val=W.readIntrinsic x) →
    (∀ x : U,(fun i=>j x.val i)=actualNativeSwitchVector (W.left x) (W.right x) (W.E x) (W.J x) (C.chart x x)) →
    ActualOriginalCompactInwardChartTraces A d j p := by
  intro C W dRead jRead
  let V₁ := v ∘ (A.chart p).symm
  let V₂ := w ∘ (A.chart p).symm
  let a := actualPairedSwitchA V₁ V₂
  let b := actualPairedSwitchB V₁ V₂ R.threshold
  let L := fun y=>(2:ℝ) • R.electric y
  let J := fun y=>(-actualPairedSwitchW V₁ V₂ y) • R.rotation y
  obtain ⟨as,bs,ls,js,reg⟩ := actual_native_inward_raw_Maxwell_representatives_and_same_smooth_scalar_amplitudes_supply_all_four_test_current_branches
    U Uo p R.room R.insideTarget v w t vs ws ts E Z R.threshold R.electric R.rotation
    R.smoothT R.smoothE R.smoothZ symU transU R.originalRead
  have agree (x : M) (hx : x∈R.band) : ActualOriginalInwardPointSwitchGerm A p x d j a b L J := by
    let X : U := ⟨x,R.bandInside hx⟩
    exact actual_original_one_canonical_crossing_germ_from_agreement_only_in_its_own_physical_open_room
      U Uo W d j p x X.property (R.registeredBand x hx).1 R.room R.roomOpen
      (R.covered (R.registeredBand x hx).2) a b L J (dRead X) (jRead X) (reg X)
  exact actualNativeCompactInwardTracesFromOnlyTheRegisteredOriginalPointSwitchGerms p R.band
    R.compactBand R.room R.compactness R.covered R.roomOpen R.insideTarget R.registeredBand sym
    (fun x hx=>trans x x ⟨A.memSource x,(R.registeredBand x hx).1⟩) d j a b L J as bs ls js agree

#print axioms ActualFixedOriginalPhysicalInwardRoom.actual_the_same_true_original_room_builds_the_canonical_crossing_trace_for_any_two_smooth_test_amplitudes
end
end EMClassification.Tod3.SwitchedFlux

