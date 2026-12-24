import integration_tod3.SpinActualTheOnePhysicalCompactInwardBandPaysAllNormalTraceInputsForBothOrders
import integration_tod3.SpinActualOneTrueOriginalInwardRoomFamilyAndSameGaussFieldsBuildTheCompactDiracProbeBookWithNoInputWeakLaws
import integration_tod3.SpinActualSpatialAtlasScalar

/-! The compact Dirac probes are now obtained from one true inward
band, its own finite physical room cover, and the original Gauss
book on the open half. All five traces and three slope bounds are
paid in those rooms for every member of the same spinor sequence.
There is neither a weak-law input nor a chosen boundary current or
an independent scalar curvature in this entry point. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry RestHarmonic SpinClifford SpinWeak SwitchedFlux SpatialChartCovariance
open scoped Topology ContDiff Matrix Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000

variable {M I Ω : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [IsManifold CutModel ∞ M] [T2Space M] [LocallyCompactSpace M] [NormalSpace M] [SigmaCompactSpace M]
  [TopologicalSpace Ω] [CompactSpace Ω] {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_one_true_native_inward_band_and_its_one_original_Gauss_source_give_all_compact_double_Dirac_probes
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (ρ : M≃ₜ M) (H : ActualNativeSpatialIsometry A ρ)
    (inv : ∀ x,ρ (ρ x)=x) (sep : ∀ x∈U,ρ x∉U) (even : ∀ x∈U,D.height (ρ x)=D.height x)
    (mark : M→ℝ) (sign : ∀ x,mark x=1 ∨ mark x= -1)
    (marked : ∀ x,F.coframe x=ᶠ[𝓝 (A.chart x x)](fun y=>actualPhysicalOrientedSpinCoframe (mark x) (A.metric x y)))
    (t s : M→ℝ) {E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo)}
    (G : ActualUnreflectedPhysicalPairedGeometry (t ∘ Subtype.val)
      (actualSpatialAtlasScalarCurvature A ∘ Subtype.val) E Z) (G₁ : ActualHorizontalPairedFirstGeometry G)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (sc : Continuous s) (ss : restActualSpatialWrittenSmooth A s) (side : U={x|0<s x})
    (ι : Ω×ℝ→M) (cover : ∀ x∈U,s x≤2→∃ y : Ω,ι (y,s x)=x)
    (fixed : ∀ y,ρ (ι (y,0))=ι (y,0)) :
    let P := (univ : Set Ω)×ˢIcc (0:ℝ) 2
    let K := ι '' P
    ContinuousOn ι P →
    (∀ a r,r∈Icc (0:ℝ) 2→s (ι (a,r))=r) →
    ∀ seeds : ∀ p : K,ActualFixedOriginalPhysicalInwardRoomSeed A U Uo t E Z p.val,
    (∀ p : K,p.val∉U→t p.val=0 ∧ (seeds p).t₀ (A.chart p.val p.val)=t p.val ∧
      (fderiv ℝ (s ∘ (A.chart p.val).symm) (A.chart p.val p.val))
        (WithLp.toLp 2 ((seeds p).Z₀ (A.chart p.val p.val)))=0) →
    (∀ q∈P,let p:=ι q
      ∃ (O : Set (Ω×ℝ)) (k : Ω×ℝ→SpaceModel),IsOpen O ∧ q∈O ∧
        ContinuousOn (A.chart p ∘ ι) O ∧ ContinuousOn k O ∧
        ∀ z∈O,z.2∈Ioo (0:ℝ) 2→ι z∈(A.chart p).source ∧
          HasDerivAt (fun r=>A.chart p (ι (z.1,r))) (k z) z.2) →
    (∀ i,∃ C : ℝ,0≤C ∧ ∀ᶠ x in D.markedEndFilter i,∀ h : x∈U,
      |E.pairing (D.height ∘ Subtype.val) ⟨x,h⟩|≤C ∧
      |Z.pairing (D.height ∘ Subtype.val) ⟨x,h⟩|≤C) →
    ∀ (ξ : ∀ x,F.PhysicalFiber x),F.SmoothSection ξ →
      ∀ (Ψ : ∀ n,F.SmoothSection (F.actualSquaredCutoffTest (D.markedCutoff n) ξ)),
      let R := actualSpatialAtlasScalarCurvature A
      let sy := fun p y hy i j=>congrFun (congrFun (sym p y hy).symm i) j
      let τ := D.markedRegularizer
      let ψ := fun n=>F.actualSquaredCutoffTest (D.markedCutoff n) ξ
      let f := fun n=>F.markedPhysicalSpinRegularizer (τ n) (ψ n)
      let η := fun k : Bool=>if k then ρ else Homeomorph.refl M
      let W := fun k=>η k ⁻¹' U
      let w := fun k n (x : U)=>f n (η k x.val)
      let r := fun k n=>actualOriginalHalfScalarZeroExtension (W k)
        (fun x=>actualPhysicalTransportSquare (w k n) E Z ⟨η k x.val,x.property⟩)
      let J₀ := D.actualCompactSourceSpinCurrent F ξ Ψ inverse sm sy
      let source := fun n=>ActualC30RFullCutoff.source F (D.markedCutoff n) (τ n) R ξ
      ∃ Bk : ActualOriginalHalfFoldedLedger D U ρ J₀ source,
        (∀ k n,AEStronglyMeasurable (r k n) (A.volume.restrict (W k))) ∧
        (∀ k n x,x∈U→let y:=actualDoubleOrderedObserve ρ k x; 0≤r k n y ∧ r k n y≤150*Bk.folded k n x) ∧
        ∀ k n p y,y∈A.halfWrittenTarget (W k) p→
          r k n ((A.chart p).symm y)=sq3 ((2:ℝ) • actualNativeFrameD (A.metric p)
            (f n ∘ (A.chart p).symm) y-f n ((A.chart p).symm y) • actualOriginalNativeTransportEPlusOnTheChosenHalf A (η k) U Uo E Z p y) := by
  intro P K ic clock seeds tauTrace jet rim ξ ξs Ψ R sy τ ψ f η W w r J₀ source
  have Kc : IsCompact K := (isCompact_univ.prod isCompact_Icc).image_of_continuousOn ic
  obtain ⟨J,rooms,roomCover⟩ :=
    actual_spin_the_true_local_original_field_rooms_produce_one_finite_banded_inward_book_on_the_actual_compact_cut
      U Uo t E Z K Kc seeds
  have roomsCover (x : M) (xu : x∈U) (xs : s x≤2) : ∃ j : J,x∈(rooms j).band := by
    have xx : 0<s x := (show x∈{y |0<s y} from side ▸ xu)
    obtain ⟨a,eq⟩ := cover x xu xs
    exact roomCover x ⟨xu,⟨(a,s x),⟨mem_univ _,xx.le,xs⟩,eq⟩⟩
  let C := A.restrictOpen U Uo
  let tS := G₁.actual_the_same_original_lapse_and_potential_make_the_threshold_smooth
  obtain ⟨faceE,faceZ,h₀,ht,he,hz,traces⟩ :=
    actual_spin_the_same_physical_compact_band_and_original_two_currents_construct_all_five_continuous_traces_and_three_slope_bounds_for_every_test
      U Uo s t ss side E Z ι ic clock tS seeds tauTrace jet
  let eu := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo E faceE
  let zu := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo Z faceZ
  have rim' (i : I) : ∃ C : ℝ,0≤C ∧ ∀ᶠ x in D.markedEndFilter i,x∈U→
      |actualDoubleSwitchedPairing (A:=A) eu D.height x|≤C ∧ |actualDoubleSwitchedPairing (A:=A) zu D.height x|≤C := by
    obtain ⟨B,hB,Kb⟩ := rim i
    refine ⟨B,hB,Kb.mono (fun x hx xu=>?_ )⟩
    let q : U := ⟨x,xu⟩
    have ep := actual_spin_original_diagonal_pairing_is_the_intrinsic_pairing_on_the_true_open_half U Uo D.height E faceE q
    have zp := actual_spin_original_diagonal_pairing_is_the_intrinsic_pairing_on_the_true_open_half U Uo D.height Z faceZ q
    exact ⟨ep.symm ▸ (hx xu).1,zp.symm ▸ (hx xu).2⟩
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
  have Rm (x : M) : R x=actualNativeFullScalarCurvature (A.metric x) (A.chart x x) := rfl
  have Ri (x : M) : R (ρ x)=R x := H.actual_own_scalar_is_reflected_metric_invariant sym pos x
  have fs (n : ℕ) : restActualSpatialWrittenSmooth A (f n) :=
    (F.actual_marked_positive_regularizer_written_smooth (τ n) (ψ n)
      (fun p=>contDiffOn_const.mul ((D.markedWeight_written_smooth inverse) p))
      (D.actual_markedRegularizer_positive n) (Ψ n)).1
  have fg (n : ℕ) : restActualSpatialWrittenSmooth A (f n ∘ ρ) :=
    H.actual_same_scalar_written_smoothness_after_the_genuine_isometry _ (fs n)
  have rows (n : ℕ) := traces (f n) (f n ∘ ρ) (fs n) (fg n)
  have openAll (n : ℕ) : ContinuousOn (f n) U ∧ ContinuousOn (f n ∘ ρ) U ∧
      ContinuousOn t U ∧ ContinuousOn (actualDoubleSwitchedPairing (A:=A) eu s) U ∧
      ContinuousOn (actualDoubleSwitchedPairing (A:=A) zu s) U :=
    ⟨(rest_mass_actual_written_lapse_continuous A (f n) (fs n)).continuousOn,
      (rest_mass_actual_written_lapse_continuous A (f n ∘ ρ) (fg n)).continuousOn,ht,he,hz⟩
  exact D.actual_same_original_inward_rooms_and_Gauss_measure_supply_the_complete_true_compact_annihilator_probe_book
    F inverse sm sy pos U Uo ρ H inv sep even mark R sign marked Rm Ri t s G G₁ faceE faceZ symC tr trC
    compatible sc ss side ι cover fixed (fun a=>(h₀ a).1) (fun j : J=>j.val.val) rooms roomsCover ξ ξs Ψ
    rim' (fun a=>(h₀ a).2) openAll (fun n=>(rows n).1) (fun n=>(rows n).2.1) (rows 0).2.2.1 (rows 0).2.2.2

#print axioms ActualSpinEndHeightCover.actual_one_true_native_inward_band_and_its_one_original_Gauss_source_give_all_compact_double_Dirac_probes
end
end EMClassification.Tod3.SpinEnd
