import integration_tod3.SpinActualTheTwoObservedTransportErrorsAreTheExactOriginalGaussFrameRowsOfOneSpinAmplitude
import integration_tod3.SpinActualTheCanonicalOriginalSwitchDensityReadsTheSamePhysicalGaussSlotAndKillingFirstGeometry
import integration_tod3.SpinActualTheOriginalSpinCoframeReadsTheTrueUnscaledCylindricalHeightUsingOnlyTheInverseMetric
import integration_tod3.SpinActualTheGenuineOriginalFoldedMaxwellDensityPaysTheTwoOrderedTransportAndConnectionPricesOfOneSpinor
import integration_tod3.SpinActualTheReflectionOfTheOneRealSpinAmplitudeIdentifiesTheSameOriginalAndCopyTransportSquares

/-! Pointwise sign and both transport prices for the exact original
Maxwell density inside the doubled Dirac book. The reflected spin
amplitude uses the actual isometry derivative; it supplies no
Maxwell component, derivative, or local curvature law. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry RestHarmonic SpinClifford SpinWeak SwitchedFlux
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 15500000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_spin_the_original_open_restriction_reads_the_same_true_native_scalar_first_jet
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (x : U) (v : M→ℝ) :
    let C := A.restrictOpen U Uo
    actualNativeFrameD (C.metric x) ((v ∘ Subtype.val) ∘ (C.chart x).symm) (C.chart x x)=
      actualNativeFrameD (A.metric x.val) (v ∘ (A.chart x.val).symm) (A.chart x.val x.val) := by
  intro C
  let y := A.chart x.val x.val
  have xy : C.chart x x=y := A.restrictOpenChart_apply U Uo x x
  have Y : y∈(C.chart x).target := xy ▸ (C.chart x).map_source (C.memSource x)
  have gr : (v ∘ Subtype.val) ∘ (C.chart x).symm=ᶠ[𝓝 y]v ∘ (A.chart x.val).symm := by
    filter_upwards [(C.chart x).open_target.eventually_mem Y] with z hz
    exact congrArg v (A.restrictOpenChart_inv_apply U Uo x z hz)
  rw [xy]
  change actualNativeFrameD (A.metric x.val) ((v ∘ Subtype.val) ∘ (C.chart x).symm) y=
    actualNativeFrameD (A.metric x.val) (v ∘ (A.chart x.val).symm) y
  unfold actualNativeFrameD normCutSpatialPartial
  rw [gr.fderiv_eq]

theorem actual_spin_the_native_marked_spin_gradient_norm_is_its_own_Cholesky_spatial_norm
    (F : ActualC30RMarkedSpinLift A) (v : M→ℝ) (x : M)
    (sym : ∀ i j,A.metric x (A.chart x x) i j=A.metric x (A.chart x x) j i)
    (pos : ∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric x (A.chart x x)) w) :
    let d := F.actualOwnScalarGradient v x
    dot d d=sq3 (actualNativeFrameD (A.metric x) (v ∘ (A.chart x).symm) (A.chart x x)) := by
  intro d
  let y := A.chart x x
  let c := v ∘ (A.chart x).symm
  calc
    dot d d=spinPhysicalQuadratic (A.metric x y)⁻¹ (normCutSpatialPartial c y) :=
      actual_spin_any_native_registered_coframe_gives_the_inverse_physical_metric_price_of_a_scalar_jet
        F x c y ((A.chart x).map_source (A.memSource x))
    _=sq3 (actualNativeFrameD (A.metric x) c y) :=
      (actual_spin_outer_frame_dual_norm_same_inverse (A.metric x y) (normCutSpatialPartial c y) sym pos).symm

theorem actual_spin_one_true_original_Gauss_Maxwell_book_gives_pointwise_positive_folded_density_and_both_observed_transport_prices
    (F : ActualC30RMarkedSpinLift A) (τ R : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x)
    (τS : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x) (Ψ : F.SmoothSection ψ)
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (po : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (ρ : M≃ₜ M) (H : ActualNativeSpatialIsometry A ρ) (inv : ∀ x,ρ (ρ x)=x)
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (sep : ∀ x∈U,ρ x∉U)
    (mark : M→ℝ) (sign : ∀ x,mark x=1 ∨ mark x= -1)
    (marked : ∀ x,F.coframe x=ᶠ[𝓝 (A.chart x x)](fun y=>actualPhysicalOrientedSpinCoframe (mark x) (A.metric x y)))
    (Rm : ∀ x,R x=actualNativeFullScalarCurvature (A.metric x) (A.chart x x))
    (Ri : ∀ x,R (ρ x)=R x)
    {t : U→ℝ} {E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo)}
    (G : ActualUnreflectedPhysicalPairedGeometry t (R ∘ Subtype.val) E Z)
    (G₁ : ActualHorizontalPairedFirstGeometry G)
    (ts : restActualSpatialWrittenSmooth (A.restrictOpen U Uo) t)
    (symC : ∀ p y,y∈((A.restrictOpen U Uo).chart p).target→
      ((A.restrictOpen U Uo).metric p y).transpose=(A.restrictOpen U Uo).metric p y)
    (trC : ∀ p q x,x∈((A.restrictOpen U Uo).chart p).source∩((A.restrictOpen U Uo).chart q).source→
      ContDiffAt ℝ 2 ((A.restrictOpen U Uo).transition p q) ((A.restrictOpen U Uo).chart p x))
    (d : Bool→M→ℝ) (off : ∀ k x,x∉U→d k x=0) :
    let C := A.restrictOpen U Uo
    let f := F.markedPhysicalSpinRegularizer τ ψ
    let η := fun k : Bool=>if k then ρ else Homeomorph.refl M
    let w := fun (k : Bool) (x : U)=>f (η k x.val)
    let r := fun k=>actualOriginalHalfScalarZeroExtension (η k ⁻¹' U)
      (fun x=>actualPhysicalTransportSquare (w k) E Z ⟨η k x.val,x.property⟩)
    let J := F.markedSpinEnergyDivergenceField τ ψ τS τ₀ Ψ sm sym
    let source := F.markedSameSpinBookSource τ R ψ
    let P := fun k x=>actualDoubleSwitchedBulk (d k) J source x+actualDoubleSwitchedBulk (d k) J source (ρ x)
    ∀ (ws : ∀ k,restActualSpatialWrittenSmooth C (w k)),
      (∀ (k : Bool) (x : U),d k x.val=
        (actualPairedWrittenPhysicalSwitch (w k) (w (!k)) t (ws k) (ws (!k)) ts E Z symC trC).readIntrinsic x) →
      ∀ k (x : U),0≤P k x.val ∧
        F.markedSameSpinBookCost τ R ψ J x.val≤P k x.val ∧
        F.markedSameSpinBookCost τ R ψ J (ρ x.val)≤P k x.val ∧
        (0≤r k (actualDoubleOrderedObserve ρ k x.val) ∧
          r k (actualDoubleOrderedObserve ρ k x.val)≤150*P k x.val) ∧
        ((f x.val)^2+(f (ρ x.val))^2)*defectQuadratic (G.S x)≤(195*commonDefectWeight (G.S x))*P k x.val := by
  intro C f η w r J source P ws read k x
  let q := x.val
  let z := ρ q
  let V := fun v : M→ℝ=>actualNativeFrameD (A.metric q) (v ∘ (A.chart q).symm) (A.chart q q)
  let dv := V f
  let dw := V (f ∘ ρ)
  let Gx := fun v : U→ℝ=>actualNativeFrameD (C.metric x) (v ∘ (C.chart x).symm) (C.chart x x)
  have sy (p : M) (y : SpaceModel) (hy : y∈(A.chart p).target) (i j : Ix3) :
      A.metric p y i j=A.metric p y j i := congrFun (congrFun (sym p y hy).symm i) j
  have fv : restActualSpatialWrittenSmooth A f := (F.actual_marked_positive_regularizer_written_smooth τ ψ τS τ₀ Ψ).1
  have ox : q∈(A.chart q).source := A.memSource q
  have oz : z∈(A.chart z).source := A.memSource z
  have yq := (A.chart q).map_source ox
  have yz := (A.chart z).map_source oz
  have Gread (j : Bool) : Gx (w j)=if j then dw else dv := by
    cases j
    · exact actual_spin_the_original_open_restriction_reads_the_same_true_native_scalar_first_jet U Uo x f
    · exact actual_spin_the_original_open_restriction_reads_the_same_true_native_scalar_first_jet U Uo x (f ∘ ρ)
  have wread (j : Bool) : w j x=if j then f z else f q := by cases j <;> rfl
  have normC : dot (F.actualOwnScalarGradient f q) (F.actualOwnScalarGradient f q)=sq3 dv ∧
      dot (F.actualOwnScalarGradient f z) (F.actualOwnScalarGradient f z)=sq3 dw := by
    refine ⟨actual_spin_the_native_marked_spin_gradient_norm_is_its_own_Cholesky_spatial_norm F f q (sy q _ yq) (po q _ yq),?_⟩
    have Q := actual_spin_the_native_marked_spin_gradient_norm_is_its_own_Cholesky_spatial_norm F f z (sy z _ yz) (po z _ yz)
    have RQ := (H.actual_reflected_scalar_amplitude_pays_the_same_original_and_copy_native_transport_squares
      inv sy po f fv q z q ox oz (fun _=>0)).2.1
    exact Q.trans RQ.symm
  obtain ⟨rd,ga,Ksy,Ktr,Ksq,dp,dn,dt⟩ := G₁.actual_registered_switched_divergence_reads_the_entire_native_original_paired_slot
    (w k) (w (!k)) (ws k) (ws (!k)) ts symC trC x
  have D : d k q=switchedDivergence (G.S x) (G.fE x) (G.X x) (Gx t) (if k then dw else dv) (if k then dv else dw)
      (G.b x) (if k then f z else f q) (if k then f q else f z)
      (G.divE x-(dot3 (G.db x) (G.S x).c+G.b x*G.divc x)/2) (Z.divergence x) := by
    calc
      d k q=switchedDivergence (G.S x) (G.fE x) (G.X x) (Gx t) (Gx (w k)) (Gx (w (!k)))
          (G.b x) (w k x) (w (!k) x)
          (G.divE x-(dot3 (G.db x) (G.S x).c+G.b x*G.divc x)/2) (Z.divergence x) :=
        (read k x).trans rd
      _=_ := by
        rw [Gread k,Gread (!k),wread k,wread (!k)]
        cases k <;> rfl
  obtain ⟨p₀,c₁,c₂,e₁,b₁⟩ := actual_genuine_folded_original_Maxwell_bulk_controls_the_selected_spin_transport_and_both_Clifford_costs
    F τ R (d k) ψ τS τ₀ Ψ sm sym po q z q z ox oz (mark q) (mark z) (sign q) (sign z)
    (marked q) (marked z) (Rm q) (Rm z) (Ri q) (off k z (sep q x.property))
    (G.S x) (G₁.K x) (G.X x) (G.fE x) (Gx (fun a=>(G.S a).p)) (Gx (fun a=>(G.S a).n))
    (G.db x) (Gx t) dv dw (G.b x) (G.divE x) (G.divc x) (Z.divergence x)
    (G.mix x) (G.dbExact x) (G.divExact x) (G.divCurvatureZero x) ga Ksy Ktr Ksq dp dn dt normC k D
  have EQ := actual_spin_both_observers_measure_at_the_exact_original_and_copy_events_the_same_two_true_local_Gauss_residuals
    U Uo ρ inv G f (ws false) (ws true) sy po k q x.property
  change r k (actualDoubleOrderedObserve ρ k q)=scalarGradError (w k x) (Gx (w k))
    (EPlus (G.S x) (G.fE x) (G.X x) (G.b x)) at EQ
  rw [Gread k,wread k] at EQ
  have E0 : 0≤r k (actualDoubleOrderedObserve ρ k q) := by
    rw [EQ]
    unfold scalarGradError sq3 dot3
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  exact ⟨p₀,c₁,c₂,⟨E0,EQ.le.trans e₁⟩,b₁⟩

#print axioms actual_spin_the_original_open_restriction_reads_the_same_true_native_scalar_first_jet
#print axioms actual_spin_the_native_marked_spin_gradient_norm_is_its_own_Cholesky_spatial_norm
#print axioms actual_spin_one_true_original_Gauss_Maxwell_book_gives_pointwise_positive_folded_density_and_both_observed_transport_prices
end
end EMClassification.Tod3.SpinEnd
