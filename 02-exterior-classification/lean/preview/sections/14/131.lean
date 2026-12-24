import integration_tod3.SpinActualTheCanonicalOpenSideCurrentHasExactlyThePhysicalDiagonalReadNeededByEveryFixedCrossingRoom
import integration_tod3.SpinActualOneFixedFamilyOfTruePhysicalInwardRoomsPaysTheCanonicalTracesForEveryDiracTestAndBothOrders
import integration_tod3.SpinActualTheTwoOriginalWeakLawsUseOnlyLocalPhysicalNormalRoomsAndTheCanonicalCompactCrossingTraceBook

/-! One actual Maxwell book gives the diagonal currents and intrinsic
divergences for both orders. The same fixed finite physical inward
cover builds all crossing trace proofs. Neither a second Maxwell book
nor a compact weak law is an external premise. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford SpinWeak RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18100000

variable {M Ω I : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M] [T2Space M] [LocallyCompactSpace M]
  [ChartedSpace SpaceModel M] [IsManifold CutModel ∞ M] [NormalSpace M] [SigmaCompactSpace M]
  [TopologicalSpace Ω] [CompactSpace Ω] [Fintype I] {A : ActualSpatialMetricAtlas M}

theorem actual_spin_the_same_physical_Maxwell_density_and_fixed_real_inward_cover_pay_both_weak_test_laws_on_the_whole_original_half
    (F : ActualC30RMarkedSpinLift A)
    (compatible : ∀ q : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ q → restActualSpatialWrittenSmooth A q)
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (s : M→ℝ) (sc : Continuous s)
    (ss : restActualSpatialWrittenSmooth A s) (side : U={x|0<s x})
    (ρ : M→M) (f t : M→ℝ) (fs : restActualSpatialWrittenSmooth A f)
    (gs : restActualSpatialWrittenSmooth A (f ∘ ρ))
    (ts : restActualSpatialWrittenSmooth (A.restrictOpen U Uo) (t ∘ Subtype.val))
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo)) (e z : M→SpaceModel)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (symU : ∀ p y,y∈((A.restrictOpen U Uo).chart p).target→
      ((A.restrictOpen U Uo).metric p y).transpose=(A.restrictOpen U Uo).metric p y)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (trU : ∀ p q x,x∈((A.restrictOpen U Uo).chart p).source∩((A.restrictOpen U Uo).chart q).source→
      ContDiffAt ℝ 2 ((A.restrictOpen U Uo).transition p q) ((A.restrictOpen U Uo).chart p x))
    (ι : Ω×ℝ→M) (cover : ∀ x∈U,s x≤2→∃ y:Ω,ι (y,s x)=x)
    (fixed : ∀ y,ρ (ι (y,0))=ι (y,0)) (clock : ∀ y,t (ι (y,0))=0)
    (p : I→M) (rooms : ∀ i,ActualFixedOriginalPhysicalInwardRoom A U Uo t E Z (p i))
    (covered : ∀ x∈U,s x≤2→∃ i,x∈(rooms i).band) :
    let C := A.restrictOpen U Uo
    let eu := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo E e
    let zu := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo Z z
    let U₀ := fun k : Bool=>if k then f ∘ ρ else f
    let V₀ := fun k : Bool=>if k then f else f ∘ ρ
    let F₀ : ∀ k,restActualSpatialWrittenSmooth A (U₀ k) := fun k=>by cases k; exact fs; exact gs
    let G₀ : ∀ k,restActualSpatialWrittenSmooth A (V₀ k) := fun k=>by cases k; exact gs; exact fs
    let u := fun (k : Bool) (x : U)=>U₀ k x.val
    let v := fun (k : Bool) (x : U)=>V₀ k x.val
    let uS : ∀ k,restActualSpatialWrittenSmooth C (u k) := fun k=>
      actual_fixed_inward_room_preserves_the_same_scalar_smoothness_under_the_genuine_open_restriction U Uo (U₀ k) (F₀ k)
    let vS : ∀ k,restActualSpatialWrittenSmooth C (v k) := fun k=>
      actual_fixed_inward_room_preserves_the_same_scalar_smoothness_under_the_genuine_open_restriction U Uo (V₀ k) (G₀ k)
    let W := fun k=>actualPairedWrittenPhysicalSwitch (u k) (v k) (t ∘ Subtype.val) (uS k) (vS k) ts E Z symU trU
    let j := fun k=>actualSpinPhysicalOriginalHalfSwitchedCurrent U ρ k f t eu zu
    let a := fun y=>(f (ι y))^2
    let b := fun y=>(f (ρ (ι y)))^2
    let h := t ∘ ι
    let e' := actualDoubleSwitchedPairing (A:=A) eu s ∘ ι
    let z' := actualDoubleSwitchedPairing (A:=A) zu s ∘ ι
    (∀ y,actualDoubleSwitchedPairing (A:=A) zu s (ι (y,0))=0) →
    (ContinuousOn f U ∧ ContinuousOn (f ∘ ρ) U ∧ ContinuousOn t U ∧
      ContinuousOn (actualDoubleSwitchedPairing (A:=A) eu s) U ∧
      ContinuousOn (actualDoubleSwitchedPairing (A:=A) zu s) U) →
    (∀ q∈({a,b,h,e',z'}:Set (Ω×ℝ→ℝ)),ContinuousOn q ((univ:Set Ω)×ˢIcc (0:ℝ) 2)) →
    ActualInwardLocalNormalSlopeBound 2 (fun y=>a y-b y) →
    ActualInwardLocalNormalSlopeBound 2 h →
    ActualInwardLocalNormalSlopeBound 2 z' →
    ∃ d : Bool→M→ℝ,
      (∀ k,Measurable (d k)) ∧ (∀ k x,x∉U→d k x=0) ∧
      (∀ k (x : U),d k x.val=(W k).readIntrinsic x) ∧
      (∀ k,ActualPhysicalCompactSwitchStokes (A:=A) (d k) (j k)) := by
  intro C eu zu U₀ V₀ F₀ G₀ u v uS vS W j a b h e' z' tangent openRows reg diff lapse shift
  have uR (k : Bool) : u k=(fun x : U=>if k then f (ρ x.val) else f x.val) := by
    cases k
    · rfl
    · rfl
  have vR (k : Bool) : v k=(fun x : U=>if k then f x.val else f (ρ x.val)) := by
    cases k
    · rfl
    · rfl
  have uk (k : Bool) : restActualSpatialWrittenSmooth C (fun x : U=>if k then f (ρ x.val) else f x.val) :=
    uR k ▸ uS k
  have vk (k : Bool) : restActualSpatialWrittenSmooth C (fun x : U=>if k then f x.val else f (ρ x.val)) :=
    vR k ▸ vS k
  obtain ⟨d,meas,off,dRead,interior⟩ :=
    actual_spin_original_canonical_divergence_and_interior_Stokes_books_are_paid_by_the_actual_two_fields_with_no_ambient_Maxwell_registration
      F U Uo ρ f t e z uk vk ts E Z trU
  have eq (k : Bool) : W k=actualPairedWrittenPhysicalSwitch
      (fun x : U=>if k then f (ρ x.val) else f x.val)
      (fun x : U=>if k then f x.val else f (ρ x.val))
      (t ∘ Subtype.val) (uk k) (vk k) ts E Z symU trU := by
    cases k
    · rfl
    · rfl
  have own (k : Bool) (x : U) : d k x.val=(W k).readIntrinsic x := by
    rw [eq]
    exact dRead k x
  have jRead (k : Bool) (x : U) : (fun i=>j k x.val i)=
      actualNativeSwitchVector ((W k).left x) ((W k).right x) ((W k).E x) ((W k).J x) (C.chart x x) := by
    rw [eq]
    exact actual_native_the_true_open_half_canonical_diagonal_current_gives_the_crossing_read_for_each_order_with_no_extra_registration
      U Uo ρ f t e z E Z uk vk ts symU trU k x
  let traces (k : Bool) (i : I) :
      {T : ActualOriginalCompactInwardChartTraces A (d k) (j k) (p i) // T.band=(rooms i).band} := by
    let R := rooms i
    let V₁ := U₀ k ∘ (A.chart (p i)).symm
    let V₂ := V₀ k ∘ (A.chart (p i)).symm
    let a₀ := actualPairedSwitchA V₁ V₂
    let b₀ := actualPairedSwitchB V₁ V₂ R.threshold
    let L := fun y=>(2:ℝ) • R.electric y
    let J := fun y=>(-actualPairedSwitchW V₁ V₂ y) • R.rotation y
    have reg := actual_native_inward_raw_Maxwell_representatives_and_same_smooth_scalar_amplitudes_supply_all_four_test_current_branches
      U Uo (p i) R.room R.insideTarget (U₀ k) (V₀ k) t (F₀ k) (G₀ k) ts E Z R.threshold R.electric R.rotation
      R.smoothT R.smoothE R.smoothZ symU trU R.originalRead
    have agree (x : M) (hx : x∈R.band) :
        ActualOriginalInwardPointSwitchGerm A (p i) x (d k) (j k) a₀ b₀ L J := by
      let X : U := ⟨x,R.bandInside hx⟩
      exact actual_original_one_canonical_crossing_germ_from_agreement_only_in_its_own_physical_open_room
        U Uo (W k) (d k) (j k) (p i) x X.property (R.registeredBand x hx).1 R.room R.roomOpen
        (R.covered (R.registeredBand x hx).2) a₀ b₀ L J (own k X) (jRead k X) (reg.2.2.2.2 X)
    let B := actualNativeCompactInwardTracesFromOnlyTheRegisteredOriginalPointSwitchGerms (p i) R.band
      R.compactBand R.room R.compactness R.covered R.roomOpen R.insideTarget R.registeredBand sym
      (fun x hx=>tr x (p i) x ⟨A.memSource x,(R.registeredBand x hx).1⟩) (d k) (j k) a₀ b₀ L J
      reg.1 reg.2.1 reg.2.2.1 reg.2.2.2.1 agree
    exact ⟨B,rfl⟩
  let T (k : Bool) (i : I) : ActualOriginalCompactInwardChartTraces A (d k) (j k) (p i) := (traces k i).val
  have band (k : Bool) (x : M) (hx : x∈U) (xs : s x≤2) : ∃ i,x∈(T k i).band := by
    obtain ⟨i,hi⟩ := covered x hx xs
    exact ⟨i,(traces k i).property.symm ▸ hi⟩
  refine ⟨d,meas,off,own,?_⟩
  exact actual_spin_both_original_weak_Stokes_laws_follow_from_the_fixed_native_crossing_books_and_local_original_normal_slope_prices
    compatible U s sc ss side ρ f t eu zu ι cover fixed clock tangent openRows d off p
    reg diff lapse shift interior T band

#print axioms actual_spin_the_same_physical_Maxwell_density_and_fixed_real_inward_cover_pay_both_weak_test_laws_on_the_whole_original_half
end
end EMClassification.Tod3.SpinEnd

