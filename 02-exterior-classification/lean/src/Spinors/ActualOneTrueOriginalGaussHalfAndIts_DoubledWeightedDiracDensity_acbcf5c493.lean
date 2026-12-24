import integration_tod3.SpinActualOneTruePhysicalInwardBandAndItsSameGaussBookSupplyEveryCompactDoubleDiracProbe
import integration_tod3.SpinActualDoubleWeightedDiracDensityUsesOnlyTheTwoOriginalSideWeakStokesLawsAndNeverRequiresMaxwellReflection
import integration_tod3.SpinActualTheSingleOriginalObserverSuppliesBothOpenHalfDiracTransportAndExactReflectedRays
import integration_tod3.SpinActualTheGenuineNullCompactSeamAndTheSameMetricIsometryProduceTheWholePhysicalDoubleMeasureSplit

/-!
The original Gauss book and its physical inward bands and rays give
dense Dirac range on the actual double. The metric and the scalar
observer are copied by the true isometry, but neither Maxwell field
leaves its original half. The volume split and true scalar curvature
are drawn from that same metric.
-/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry RestHarmonic SpinClifford SpinWeak SwitchedFlux
  SpatialChartCovariance
open scoped Topology ContDiff Matrix Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000

variable {M I Ω : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [IsManifold CutModel ∞ M] [T2Space M] [LocallyCompactSpace M] [NormalSpace M] [SigmaCompactSpace M]
  [TopologicalSpace Ω] [CompactSpace Ω] {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_one_genuine_original_gauss_half_has_dense_true_doubled_Dirac_range
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A) (B : ActualSpinBorelPartition A)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (ρ : M≃ₜ M) (H : ActualNativeSpatialIsometry A ρ)
    (inv : ∀ x,ρ (ρ x)=x) (height : ∀ x,D.height (ρ x)=D.height x)
    (cut : ∀ n x,x∈U→D.markedCutoff n (ρ x)=D.markedCutoff n x)
    (mark : M→ℝ) (sign : ∀ x,mark x=1 ∨ mark x= -1)
    (marked : ∀ p y,y∈(A.chart p).target→F.coframe p y=actualPhysicalOrientedSpinCoframe (mark p) (A.metric p y))
    (t s : M→ℝ) {E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo)}
    (G : ActualUnreflectedPhysicalPairedGeometry (t ∘ Subtype.val)
      (actualSpatialAtlasScalarCurvature A ∘ Subtype.val) E Z) (G₁ : ActualHorizontalPairedFirstGeometry G)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (sc : Continuous s) (ss : restActualSpatialWrittenSmooth A s) (side : U={x|0<s x})
    (ι : Ω×ℝ→M) (cover : ∀ x∈U,s x≤2→∃ y : Ω,ι (y,s x)=x)
    (fixed : ∀ y,ρ (ι (y,0))=ι (y,0))
    (anti : ∀ x,s (ρ x)= -s x) (original : IsPreconnected U) (null : A.volume {x : M | s x=0}=0)
    (R₀ : ℝ) (R₀p : 0≤R₀) (Rb : ∀ x,|actualSpatialAtlasScalarCurvature A x|≤R₀)
    (b V : ℝ)
    (native : ∀ i x,x∈D.tail i→2<D.depth i x→
      ∃ p,∃ _ : x∈(A.chart p).source,
        let d := F.nativeScalarGradient p (D.depth i ∘ (A.chart p).symm) (A.chart p x)
        SpinClifford.dot d d≤b^2)
    (endVol : ∀ (i : I) (k : ℕ),A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}≤ENNReal.ofReal V)
    (rays : ActualMarkedOneSidedRays (A:=A) D U
      (actualOriginalNativeTransportEPlusOnTheChosenHalf A (Homeomorph.refl M) U Uo E Z) Y μ) :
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
    (B.actualWeightedDiracRange F sm D.markedWeight D.markedWeight_continuous D.markedWeight_positive).topologicalClosure=⊤ := by
  classical
  intro P K ic clock seeds trace jet rim
  let η := fun k : Bool=>if k then ρ else Homeomorph.refl M
  let W := fun k=>η k ⁻¹' U
  let Eplus := fun k=>actualOriginalNativeTransportEPlusOnTheChosenHalf A (η k) U Uo E Z
  let R := actualSpatialAtlasScalarCurvature A
  have sy (p : M) (y : SpaceModel) (hy : y∈(A.chart p).target) (i j : Ix3) :
      A.metric p y i j=A.metric p y j i := congrFun (congrFun (sym p y hy).symm i) j
  obtain ⟨Wo,Epos,rays',_⟩ :=
    actual_the_same_original_observer_and_its_genuine_image_give_the_entire_two_open_half_Dirac_transport_book μ
      sm ρ H inv U Uo E Z sy pos height rays
  let ownRays (k : Bool) : ActualMarkedOneSidedRays (A:=A) D (W k) (Eplus k) Y μ := Classical.choice (rays' k)
  have Pf : W false={x : M | 0<s x} := side
  have Pt : W true={x : M | s x<0} := by
    ext x
    change ρ x∈U↔s x<0
    rw [side]
    change 0<s (ρ x)↔s x<0
    rw [anti,neg_pos]
  have op : IsPreconnected {x : M | 0<s x} := side ▸ original
  obtain ⟨_,_,fp,tp,_,_,_,dense,split,copy⟩ :=
    actual_spin_the_signed_original_double_and_its_true_isometry_produce_both_open_half_measures_and_the_dense_full_support
      s sc ρ H anti null op
  have Wp (k : Bool) : IsPreconnected (W k) := by
    cases k
    · rw [Pf]
      exact fp
    · rw [Pt]
      exact tp
  have covered : closure (W false∪W true)=univ := by
    rw [Pf,Pt]
    exact dense
  have volumes : A.volume.restrict (W false)+A.volume.restrict (W true)=A.volume := by
    rw [Pf,Pt]
    exact split
  have MP : MeasurePreserving ρ (A.volume.restrict (W false)) (A.volume.restrict (W true)) := by
    rw [Pf,Pt]
    exact copy
  have sep (x : M) (hx : x∈U) : ρ x∉U := by
    have s₀ : 0<s x := (show x∈{u | 0<s u} from side ▸ hx)
    intro h
    have z : 0<s (ρ x) := (show ρ x∈{u | 0<s u} from side ▸ h)
    rw [anti] at z
    linarith only [s₀,z]
  have m₁ (p : M) : mark p*mark p=1 := by
    rcases sign p with h|h <;> norm_num [h]
  have mk (p : M) : F.coframe p=ᶠ[𝓝 (A.chart p p)] fun y=>actualPhysicalOrientedSpinCoframe (mark p) (A.metric p y) :=
    ((A.chart p).open_target.eventually_mem ((A.chart p).map_source (A.memSource p))).mono (fun y hy=>marked p y hy)
  have Rc : Continuous R := (actual_spatial_atlas_scalar_production A sm sym pos).1
  apply D.actual_marked_double_Dirac_dense_from_the_true_original_half_weak_Stokes_books μ F B inverse sm
    W Wo Wp covered volumes ρ MP cut compatible Eplus Epos ownRays b V native endVol R Rc R₀ R₀p Rb
    (fun p _=>mark p) (fun p _ _=>m₁ p) (fun _ _ _=>EventuallyEq.rfl) marked sy pos
  intro ξ ξs _ Ψ J₀ source ψ f
  obtain ⟨Bk,hR,hP,hO⟩ := D.actual_one_true_native_inward_band_and_its_one_original_Gauss_source_give_all_compact_double_Dirac_probes
    F inverse sm sym pos U Uo ρ H inv sep (fun x _=>height x) mark sign mk t s G G₁
      compatible sc ss side ι cover fixed ic clock seeds trace jet rim ξ ξs Ψ
  let r := fun k n=>actualOriginalHalfScalarZeroExtension (W k)
    (fun x=>actualPhysicalTransportSquare (fun y : U=>f n (η k y.val)) E Z ⟨η k x.val,x.property⟩)
  exact ⟨Bk,r,hR,hP,hO⟩

#print axioms ActualSpinEndHeightCover.actual_one_genuine_original_gauss_half_has_dense_true_doubled_Dirac_range
end
end EMClassification.Tod3.SpinEnd
