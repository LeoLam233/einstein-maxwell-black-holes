import integration_tod3.SpinActualRestrictedSameSectionAndMass
import integration_tod3.SpinActualSameFoldedMarkPaysNativePlus
import integration_tod3.SpinActualNativeDiracMetricGerm
import integration_tod3.SpinActualSpatialAtlasScalar
import integration_tod3.SpinActualPhysicalScalarTransportResidual
import integration_tod3.SpinActualWrittenScalarSmoothnessFollowsTheSamePhysicalReflectionAndGenuineRestriction

/-!
Restrict the *same* corrected physical spinor to its literal original
open half. Its true pointwise normalized connection bill in every
original chart is paid by the folded physical budget of the double.
Restriction does not introduce a new connection, spin lift, metric,
electric vector or normalizing function.
-/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry RestHarmonic SpinClifford SpinWeak SwitchedFlux SpatialChartCovariance
  SpinRegularization
open scoped Topology ContDiff Matrix Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000

theorem actual_spin_the_normalized_native_plus_jet_depends_only_on_its_actual_spinor_and_scalar_germs
    (h : SpatialCov2) {z w : SpaceModel→Spin} {τ υ : SpaceModel→ℝ} {y : SpaceModel}
    (Z : z=ᶠ[𝓝 y] w) (T : τ=ᶠ[𝓝 y] υ) (E : Tangent) (i : Ix3) :
    actualNativeNormalizedPlusJet h z τ y E i=actualNativeNormalizedPlusJet h w υ y E i := by
  let u := fun a=>normalizedSpin (actualNativeRegSpinF z τ a) (z a)
  let v := fun a=>normalizedSpin (actualNativeRegSpinF w υ a) (w a)
  have near : u=ᶠ[𝓝 y] v := by
    filter_upwards [Z,T] with a hz ht
    change normalizedSpin (f (sqSpin (z a)) (τ a)) (z a)=normalizedSpin (f (sqSpin (w a)) (υ a)) (w a)
    rw [hz,ht]
  have dp (j : Ix3) : actualNativeSpinPartial j u y=actualNativeSpinPartial j v y := by
    funext k
    unfold actualNativeSpinPartial
    have X := (near.fun_comp (fun q : Spin=>q k)).fderiv_eq (𝕜:=ℝ)
    exact DFunLike.congr_fun X (endUnitAxis j)
  have cov (j : Ix3) : actualNativeSpinCov h j u y=actualNativeSpinCov h j v y := by
    unfold actualNativeSpinCov
    rw [dp j,near.eq_of_nhds]
  change actualNativeOrthoSpinFirst h u y i+(1/2:ℂ) • clV E (cl i (u y))=
    actualNativeOrthoSpinFirst h v y i+(1/2:ℂ) • clV E (cl i (v y))
  have core : actualNativeOrthoSpinFirst h u y i=actualNativeOrthoSpinFirst h v y i := by
    unfold actualNativeOrthoSpinFirst
    simp only [cov]
  rw [core,near.eq_of_nhds]

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_spin_the_same_folded_price_bounds_all_normalized_connection_rows_on_the_literal_original_half
    (F : ActualC30RMarkedSpinLift A) (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x)
    (τs : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τp : ∀ x,0<τ x) (Ψ : F.SmoothSection ψ)
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (mark : M→ℝ) (sign : ∀ x,mark x=1 ∨ mark x= -1)
    (marked : ∀ p y,y∈(A.chart p).target→F.coframe p=ᶠ[𝓝 y](fun v=>actualPhysicalOrientedSpinCoframe (mark p) (A.metric p v)))
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo)) (P : M→ℝ) :
    let C := A.restrictOpen U Uo
    let F₀ := F.restrictOpenPhysical U Uo
    let ψ₀ := F.restrictPhysicalSection U Uo ψ
    let R := actualSpatialAtlasScalarCurvature A
    let f := F.markedPhysicalSpinRegularizer τ ψ
    let J := F.markedSpinEnergyDivergenceField τ ψ τs τp Ψ sm sym
    (∀ x : U,F.markedSameSpinBookCost τ R ψ J x.val≤P x.val) →
    (∀ x : U,actualPhysicalTransportSquare (f ∘ Subtype.val) E Z x≤150*P x.val) →
    ∀ p y,y∈(C.chart p).target→
      let z := markedSpinWrittenUnoriented F₀ ψ₀ p (mark p.val)
      let a := (τ ∘ Subtype.val) ∘ (C.chart p).symm
      let e := actualPhysicalTransportNativeEPlus E Z p y
      (∑ k : Ix3,sqSpin (actualNativeNormalizedPlusJet (C.metric p) z a y e k))≤
        226*P ((C.chart p).symm y).val := by
  intro C F₀ ψ₀ R f J cost transport p y hy z a e
  let x := (C.chart p).symm y
  have Hx : x∈(C.chart p).source := (C.chart p).map_target hy
  have Eq : (C.chart p) x=y := (C.chart p).right_inv hy
  have oldX : x.val∈(A.chart p.val).source := A.restrictOpenChart_mem_ambient U Uo p x Hx
  have oldEy : (A.chart p.val) x.val=y := (A.restrictOpenChart_apply U Uo p x).symm.trans Eq
  have oldY : y∈(A.chart p.val).target := oldEy ▸ (A.chart p.val).map_source oldX
  have ex : (A.chart p.val).symm y=x.val := oldEy ▸ (A.chart p.val).left_inv oldX
  have fs : restActualSpatialWrittenSmooth A f :=
    (F.actual_marked_positive_regularizer_written_smooth τ ψ τs τp Ψ).1
  have fr : restActualSpatialWrittenSmooth C (f ∘ Subtype.val) :=
    A.actual_written_scalar_remains_smooth_in_the_true_open_restricted_atlas U Uo f fs
  have sy (j k : Ix3) : C.metric p ((C.chart p) x) j k=C.metric p ((C.chart p) x) k j := by
    rw [Eq]
    exact congrFun (congrFun (sym p.val y oldY).symm j) k
  have po (v : Tangent) (v₀ : v≠0) : 0<spinPhysicalQuadratic (C.metric p ((C.chart p) x)) v := by
    rw [Eq]
    exact pos p.val y oldY v v₀
  have old := actual_physicalTransportSquare_from_native_frame (f ∘ Subtype.val) fr E Z p x Hx sy po
  change actualPhysicalTransportSquare (f ∘ Subtype.val) E Z x=
    sq3 ((2:ℝ) • actualNativeFrameD (C.metric p) ((f ∘ Subtype.val) ∘ (C.chart p).symm) ((C.chart p) x)-
      f x.val • actualPhysicalTransportNativeEPlus E Z p ((C.chart p) x)) at old
  rw [Eq] at old
  have germ (g : M→ℝ) : (g ∘ Subtype.val) ∘ (C.chart p).symm=ᶠ[𝓝 y]g ∘ (A.chart p.val).symm := by
    filter_upwards [(C.chart p).open_target.eventually_mem hy] with v hv
    exact congrArg g (A.restrictOpenChart_inv_apply U Uo p v hv)
  have grad : actualNativeFrameD (C.metric p) ((f ∘ Subtype.val) ∘ (C.chart p).symm) y=
      actualNativeFrameD (A.metric p.val) (f ∘ (A.chart p.val).symm) y :=
    actual_native_frameD_reads_same_scalar_germ (A.metric p.val) (germ f)
  have price : scalarGradError (f ((A.chart p.val).symm y))
      (actualNativeFrameD (A.metric p.val) (f ∘ (A.chart p.val).symm) y) e≤150*P ((A.chart p.val).symm y) := by
    have B := transport x
    rw [old,grad] at B
    rw [ex]
    exact B
  have cc : R ((A.chart p.val).symm y)=actualNativeFullScalarCurvature (A.metric p.val) y := by
    rw [ex,←oldEy]
    exact (actual_spatial_atlas_scalar_production A sm sym pos).2 p.val x.val oldX
  have en : F.markedSameSpinBookCost τ R ψ J ((A.chart p.val).symm y)≤P ((A.chart p.val).symm y) := by
    rw [ex]
    exact cost x
  have jet :=
    actual_marked_native_plus_from_same_folded_physical_point F τ R ψ τs τp Ψ sm sym pos p.val y oldY
      (mark p.val) (sign p.val) (marked p.val y oldY) cc e _ en price
  have zGerm : z=ᶠ[𝓝 y] markedSpinWrittenUnoriented F ψ p.val (mark p.val) := by
    filter_upwards [(C.chart p).open_target.eventually_mem hy] with v hv
    exact congrArg (nativeSpinQAction (nativeSpinQConj (actualSpinSignQuaternion (mark p.val))))
      (F.restrictPhysicalSection_written_same_native_spinor U Uo ψ p v hv)
  calc
    _=(∑ k : Ix3,sqSpin (actualNativeNormalizedPlusJet (A.metric p.val)
        (markedSpinWrittenUnoriented F ψ p.val (mark p.val)) (τ ∘ (A.chart p.val).symm) y e k)) := by
      apply Finset.sum_congr rfl
      intro k _
      exact congrArg sqSpin (actual_spin_the_normalized_native_plus_jet_depends_only_on_its_actual_spinor_and_scalar_germs
        (A.metric p.val) zGerm (germ τ) e k)
    _≤_ := by
      rw [ex] at jet
      exact jet

#print axioms actual_spin_the_normalized_native_plus_jet_depends_only_on_its_actual_spinor_and_scalar_germs
#print axioms actual_spin_the_same_folded_price_bounds_all_normalized_connection_rows_on_the_literal_original_half
end
end EMClassification.Tod3.SpinEnd
