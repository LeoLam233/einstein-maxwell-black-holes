import integration_tod3.SpinActualTheOnePhysicalCompactInwardBandPaysAllNormalTraceInputsForBothOrders
import integration_tod3.SpinActualTheOneCanonicalMaxwellBookAndItsFixedInwardRoomsProduceBothGlobalWeakLawsWithNoInputCurrents
import integration_tod3.SpinActualSpatialAtlasScalar
import integration_tod3.SpinActualOneCanonicalOriginalMaxwellBookPaysBothPhysicalOrdersOfTheFoldedDiracDensity

/-!
One compact inward band attaches the original two physical currents and
their weak switch to *any* smooth doubled spinor. Compact support of the
spinor is not a trace hypothesis. Only the scalar regularizer is read on
the opposite side. This is the common book needed before imposition of the
different rim limits for the compact and growing tests.
-/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry RestHarmonic SpinClifford SpinWeak SwitchedFlux SpatialChartCovariance
open scoped Topology ContDiff Matrix Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 20000000

variable {M Ω : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [IsManifold CutModel ∞ M] [T2Space M] [LocallyCompactSpace M] [NormalSpace M] [SigmaCompactSpace M]
  [TopologicalSpace Ω] [CompactSpace Ω] {A : ActualSpatialMetricAtlas M}

theorem actual_spin_the_same_true_inward_band_pays_the_two_local_physical_orders_for_every_growing_or_compact_regularized_spinor
    (F : ActualC30RMarkedSpinLift A)
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (ρ : M≃ₜ M) (H : ActualNativeSpatialIsometry A ρ)
    (inv : ∀ x,ρ (ρ x)=x) (sep : ∀ x∈U,ρ x∉U)
    (mark : M→ℝ) (sign : ∀ x,mark x=1 ∨ mark x= -1)
    (marked : ∀ x,F.coframe x=ᶠ[𝓝 (A.chart x x)](fun y=>actualPhysicalOrientedSpinCoframe (mark x) (A.metric x y)))
    (t s : M→ℝ) {E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo)}
    (G : ActualUnreflectedPhysicalPairedGeometry (t ∘ Subtype.val)
      (actualSpatialAtlasScalarCurvature A ∘ Subtype.val) E Z) (G₁ : ActualHorizontalPairedFirstGeometry G)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (sc : Continuous s) (ss : restActualSpatialWrittenSmooth A s) (side : U={x|0<s x})
    (ι : Ω×ℝ→M) (cover : ∀ x∈U,s x≤2→∃ y : Ω,ι (y,s x)=x)
    (fixed : ∀ y,ρ (ι (y,0))=ι (y,0)) :
    let L := (univ : Set Ω)×ˢIcc (0:ℝ) 2
    let K := ι '' L
    ContinuousOn ι L →
    (∀ a r,r∈Icc (0:ℝ) 2→s (ι (a,r))=r) →
    ∀ seeds : ∀ p : K,ActualFixedOriginalPhysicalInwardRoomSeed A U Uo t E Z p.val,
    (∀ p : K,p.val∉U→t p.val=0 ∧ (seeds p).t₀ (A.chart p.val p.val)=t p.val ∧
      (fderiv ℝ (s ∘ (A.chart p.val).symm) (A.chart p.val p.val))
        (WithLp.toLp 2 ((seeds p).Z₀ (A.chart p.val p.val)))=0) →
    (∀ q∈L,let p:=ι q
      ∃ (O : Set (Ω×ℝ)) (k : Ω×ℝ→SpaceModel),IsOpen O ∧ q∈O ∧
        ContinuousOn (A.chart p ∘ ι) O ∧ ContinuousOn k O ∧
        ∀ z∈O,z.2∈Ioo (0:ℝ) 2→ι z∈(A.chart p).source ∧
          HasDerivAt (fun r=>A.chart p (ι (z.1,r))) (k z) z.2) →
    ∃ faceE faceZ : M→SpaceModel,
      let eu := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo E faceE
      let zu := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo Z faceZ
      ∀ (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x)
        (τs : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τp : ∀ x,0<τ x) (Ψ : F.SmoothSection ψ),
      let R := actualSpatialAtlasScalarCurvature A
      let f := F.markedPhysicalSpinRegularizer τ ψ
      let J := F.markedSpinEnergyDivergenceField τ ψ τs τp Ψ sm sym
      let source := F.markedSameSpinBookSource τ R ψ
      let j := fun k=>actualSpinPhysicalOriginalHalfSwitchedCurrent U ρ k f t eu zu
      ∃ d : Bool→M→ℝ,
        let P := fun k x=>actualDoubleSwitchedBulk (d k) J source x+
          actualDoubleSwitchedBulk (d k) J source (ρ x)
        (∀ k,Measurable (d k)) ∧
        (∀ k,ActualPhysicalCompactSwitchStokes (A:=A) (d k) (j k)) ∧
        ∀ k (x : U),
          let r := actualPhysicalTransportSquare
            (fun z : U=>f ((if k then ρ else Homeomorph.refl M) z.val)) E Z x
          0≤P k x.val ∧
          F.markedSameSpinBookCost τ R ψ J x.val≤P k x.val ∧
          F.markedSameSpinBookCost τ R ψ J (ρ x.val)≤P k x.val ∧
          0≤r ∧ r≤150*P k x.val ∧
          ((f x.val)^2+(f (ρ x.val))^2)*defectQuadratic (G.S x)≤(195*commonDefectWeight (G.S x))*P k x.val := by
  classical
  intro L K ic clock seeds tauTrace jet
  have Kc : IsCompact K := (isCompact_univ.prod isCompact_Icc).image_of_continuousOn ic
  obtain ⟨I,rooms,roomCover⟩ :=
    actual_spin_the_true_local_original_field_rooms_produce_one_finite_banded_inward_book_on_the_actual_compact_cut
      U Uo t E Z K Kc seeds
  have roomsCover (x : M) (xu : x∈U) (xs : s x≤2) : ∃ i : I,x∈(rooms i).band := by
    have xx : 0<s x := (show x∈{y | 0<s y} from side ▸ xu)
    obtain ⟨y,eq⟩ := cover x xu xs
    exact roomCover x ⟨xu,⟨(y,s x),⟨mem_univ _,xx.le,xs⟩,eq⟩⟩
  let C := A.restrictOpen U Uo
  let tS := G₁.actual_the_same_original_lapse_and_potential_make_the_threshold_smooth
  obtain ⟨faceE,faceZ,zero,ht,he,hz,traces⟩ :=
    actual_spin_the_same_physical_compact_band_and_original_two_currents_construct_all_five_continuous_traces_and_three_slope_bounds_for_every_test
      U Uo s t ss side E Z ι ic clock tS seeds tauTrace jet
  refine ⟨faceE,faceZ,?_⟩
  intro eu zu τ ψ τs τp Ψ R f J source j
  have symC (p : U) (y : SpaceModel) (hy : y∈(C.chart p).target) :
      (C.metric p y).transpose=C.metric p y := by
    have hp : y∈A.halfWrittenTarget U p.val := A.restrictOpenChart_target U Uo p ▸ hy
    exact sym p.val y hp.1
  have tr (p q x : M) (hx : x∈(A.chart p).source∩(A.chart q).source) :
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x) := by
    have tx : A.chart p x∈A.spinOverlap p q := by
      refine ⟨(A.chart p).map_source hx.1,?_⟩
      change (A.chart p).symm (A.chart p x)∈(A.chart q).source
      rw [(A.chart p).left_inv hx.1]
      exact hx.2
    exact ((sm p q).contDiffAt ((A.spinOverlap p q).isOpen.mem_nhds tx)).of_le (by simp)
  have trC (p q x : U) (hx : x∈(C.chart p).source∩(C.chart q).source) :
      ContDiffAt ℝ 2 (C.transition p q) (C.chart p x) := by
    have old := tr p.val q.val x.val ⟨A.restrictOpenChart_mem_ambient U Uo p x hx.1,
      A.restrictOpenChart_mem_ambient U Uo q x hx.2⟩
    have ep := A.restrictOpen_transition_germ U Uo p q (C.chart p x) ((C.chart p).map_source hx.1)
    rw [←A.restrictOpenChart_apply U Uo p x] at old
    exact old.congr_of_eventuallyEq ep
  have fs : restActualSpatialWrittenSmooth A f :=
    (F.actual_marked_positive_regularizer_written_smooth τ ψ τs τp Ψ).1
  have fg : restActualSpatialWrittenSmooth A (f ∘ ρ) :=
    H.actual_same_scalar_written_smoothness_after_the_genuine_isometry _ fs
  obtain ⟨a,b₀,b₁,b₂⟩ := traces f (f ∘ ρ) fs fg
  have openRows : ContinuousOn f U ∧ ContinuousOn (f ∘ ρ) U ∧ ContinuousOn t U ∧
      ContinuousOn (actualDoubleSwitchedPairing (A:=A) eu s) U ∧
      ContinuousOn (actualDoubleSwitchedPairing (A:=A) zu s) U :=
    ⟨(rest_mass_actual_written_lapse_continuous A f fs).continuousOn,
      (rest_mass_actual_written_lapse_continuous A (f ∘ ρ) fg).continuousOn,ht,he,hz⟩
  obtain ⟨d,meas,off,read,laws⟩ :=
    actual_spin_the_same_physical_Maxwell_density_and_fixed_real_inward_cover_pay_both_weak_test_laws_on_the_whole_original_half
      F compatible U Uo s sc ss side ρ f t fs fg tS E Z faceE faceZ sym symC tr trC ι cover fixed
      (fun y=>(zero y).1) (fun i : I=>i.val.val) rooms roomsCover (fun y=>(zero y).2) openRows a b₀ b₁ b₂
  let η (k : Bool) : M≃ₜ M := if k then ρ else Homeomorph.refl M
  let w (k : Bool) (x : U) := f (η k x.val)
  have ws (k : Bool) : restActualSpatialWrittenSmooth C (w k) := by
    cases k
    · exact A.actual_written_scalar_remains_smooth_in_the_true_open_restricted_atlas U Uo f fs
    · exact A.actual_written_scalar_remains_smooth_in_the_true_open_restricted_atlas U Uo (f ∘ ρ) fg
  have reads (k : Bool) (x : U) :
      d k x.val=(actualPairedWrittenPhysicalSwitch (w k) (w (!k)) (t ∘ Subtype.val)
        (ws k) (ws (!k)) tS E Z symC trC).readIntrinsic x := by
    cases k
    · exact read false x
    · exact read true x
  refine ⟨d,meas,laws,?_⟩
  intro k x r
  let y := actualDoubleOrderedObserve ρ k x.val
  have Rm (z : M) : R z=actualNativeFullScalarCurvature (A.metric z) (A.chart z z) := rfl
  have Ri (z : M) : R (ρ z)=R z := H.actual_own_scalar_is_reflected_metric_invariant sym pos z
  obtain ⟨pp,c0,c1,rr,geom⟩ :=
    actual_spin_one_true_original_Gauss_Maxwell_book_gives_pointwise_positive_folded_density_and_both_observed_transport_prices
      F τ R ψ τs τp Ψ sm sym pos ρ H inv U Uo sep mark sign marked Rm Ri G G₁ tS symC trC d off ws reads k x
  let W : Set M := (η k) ⁻¹' U
  have h : y∈W := by
    change η k (actualDoubleOrderedObserve ρ k x.val)∈U
    cases k
    · exact x.property
    · change ρ (ρ x.val)∈U
      rw [inv]
      exact x.property
  have eqX : (⟨η k y,h⟩ : U)=x := by
    apply Subtype.ext
    cases k
    · rfl
    · exact inv x.val
  have rq : r=actualOriginalHalfScalarZeroExtension W
      (fun z=>actualPhysicalTransportSquare (w k) E Z ⟨η k z.val,z.property⟩) y := by
    unfold actualOriginalHalfScalarZeroExtension
    rw [dif_pos h]
    exact congrArg (actualPhysicalTransportSquare (w k) E Z) eqX.symm
  have rr' : 0≤r ∧ r≤150*(actualDoubleSwitchedBulk (d k) J source x.val+
      actualDoubleSwitchedBulk (d k) J source (ρ x.val)) := by
    rw [rq]
    exact rr
  exact ⟨pp,c0,c1,rr'.1,rr'.2,geom⟩

#print axioms actual_spin_the_same_true_inward_band_pays_the_two_local_physical_orders_for_every_growing_or_compact_regularized_spinor
end
end EMClassification.Tod3.SpinEnd
