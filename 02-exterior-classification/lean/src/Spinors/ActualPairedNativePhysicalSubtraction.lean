import integration_tod3.SpinActualMarkedPhysicalEnergyBook
import integration_tod3.PairedFluxResidual

/-! Exact pointwise subtraction of the paired scalar chain from
the two real marked spin-energy books. The section metric, the
two test amplitudes, and the two original currents are identical
on both sides of the equality. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 RestHarmonic SpinClifford SpinRegularization PairedGeometry
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_marked_written_gradient_square_on_same_chart
    (F : ActualC30RMarkedSpinLift A) (f : M→ℝ) (fs : restActualSpatialWrittenSmooth A f)
    (p x : M) (px : x∈(A.chart p).source) (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (sym : ∀ y∈(A.chart p).target,∀ a b,A.metric p y a b=A.metric p y b a)
    (pos : ∀ y∈(A.chart p).target,∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (mark : F.coframe p=ᶠ[𝓝 (A.chart p x)](fun y=>actualPhysicalOrientedSpinCoframe σ (A.metric p y))) :
    dot (F.actualOwnScalarGradient f x) (F.actualOwnScalarGradient f x)=
      sq3 (actualNativeFrameD (A.metric p) (f ∘ (A.chart p).symm) (A.chart p x)) := by
  let e := A.chart p
  let y := e x
  have s2 : σ*σ=1 := by rcases hσ with u|u <;> norm_num [u]
  have yT := e.map_source px
  obtain ⟨E,_⟩ := F.actual_marked_frameGamma_of_constant_orientation p yT σ s2 sym pos mark
  have D := F.actual_marked_nativeScalarGradient_is_oriented_canonical p y (f ∘ e.symm) σ E
  have G := F.actual_marked_scalar_gradient_square_reads_same_actual_chart f fs (A.memSource x) px
  change dot (F.actualOwnScalarGradient f x) (F.actualOwnScalarGradient f x)=
    dot (F.nativeScalarGradient p (f ∘ e.symm) y) (F.nativeScalarGradient p (f ∘ e.symm) y) at G
  rw [D,actual_orientation_diagonal_preserves_gradient_dot σ s2] at G
  exact G

theorem actual_paired_same_two_physical_spin_books_subtract
    (F G : ActualC30RMarkedSpinLift A) (R t τ υ : M→ℝ)
    (ψ : ∀ x,F.PhysicalFiber x) (ζ : ∀ x,G.PhysicalFiber x)
    (τS : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x)
    (υS : ActualC30RMarkedSpinLift.SmoothRealScalar A υ) (υ₀ : ∀ x,0<υ x)
    (Ψ : F.SmoothSection ψ) (Z : G.SmoothSection ζ)
    (ts : restActualSpatialWrittenSmooth A t)
    (EStarField ZField : RestActualSpatialDivergenceField A)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (p x : M) (px : x∈(A.chart p).source)
    (σ ς : ℝ) (hσ : σ=1 ∨ σ= -1) (hς : ς=1 ∨ ς= -1)
    (mark : F.coframe p=ᶠ[𝓝 (A.chart p x)](fun y=>actualPhysicalOrientedSpinCoframe σ (A.metric p y)))
    (mark' : G.coframe p=ᶠ[𝓝 (A.chart p x)](fun y=>actualPhysicalOrientedSpinCoframe ς (A.metric p y)))
    (S : ActualPairSlot) (e X db : V3) (b divE divc : ℝ)
    (teq : t x=S.t)
    (eeq : (fun i=>EStarField.vector p (A.chart p x) i)=
      (actualSpinFrame (A.metric p (A.chart p x))).mulVec (EStar S e b))
    (Zeq : (fun i=>ZField.vector p (A.chart p x) i)=
      (actualSpinFrame (A.metric p (A.chart p x))).mulVec (cross3 X S.c))
    (srcMix : sq3 X+b^2=S.W₀)
    (dbEq : db=(-S.n) • S.magnetic-cross3 X e)
    (divEq : divE=dot3 S.c db) (cEq : divc=0)
    (divStar : EStarField.divergence x=divE-(dot3 db S.c+b*divc)/2)
    (gauss : halfScalarCurvature S e X b (ZField.divergence x)=R x/2) :
    let v := F.markedPhysicalSpinRegularizer τ ψ
    let w := G.markedPhysicalSpinRegularizer υ ζ
    let vs := (F.actual_marked_positive_regularizer_written_smooth τ ψ τS τ₀ Ψ).1
    let ws := (G.actual_marked_positive_regularizer_written_smooth υ ζ υS υ₀ Z).1
    let J := F.markedSpinEnergyDivergenceField τ ψ τS τ₀ Ψ smooth sym
    let K := G.markedSpinEnergyDivergenceField υ ζ υS υ₀ Z smooth sym
    let B := actualPairedWrittenPhysicalSwitch v w t vs ws ts EStarField ZField sym tr
    let D := fun (a : M→ℝ)=>actualNativeFrameD (A.metric p) (a ∘ (A.chart p).symm) (A.chart p x)
    (F.markedSameSpinBookSource τ R ψ x+G.markedSameSpinBookSource υ R ζ x)+
      (J.divergence x+K.divergence x)-B.readIntrinsic x=
      Ractual S e X (D t) b (v x) (w x) (D v) (D w)+
      (F.markedSameSpinBookCost τ R ψ J x+G.markedSameSpinBookCost υ R ζ K x) := by
  intro v w vs ws J K B D
  have sy (y : SpaceModel) (hy : y∈(A.chart p).target) (a b : Ix3) :
      A.metric p y a b=A.metric p y b a := congrFun (congrFun (sym p y hy) b) a
  have read := actual_paired_physical_switch_reads_original_book v w t vs ws ts EStarField ZField
    sym tr p x px S e X b teq eeq Zeq
  change B.readIntrinsic x=switchedDivergence S e X (D t) (D v) (D w) b (v x) (w x)
    (EStarField.divergence x) (ZField.divergence x) at read
  have v0 : 0<v x := source_f_positive (F.actual_marked_squaredNorm_nonnegative (ψ x)) (τ₀ x)
  have vW : 0<(v x)^2+(w x)^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos v0) (sq_nonneg _)
  have sc := actual_scalar_local_identity S e X db (D t) (D v) (D w)
    b (v x) (w x) divE divc (ZField.divergence x) vW srcMix dbEq divEq cEq
  dsimp only at sc
  rw [←divStar,←read,gauss] at sc
  have va := actual_marked_written_gradient_square_on_same_chart F v vs p x px σ hσ sy (pos p) mark
  have wa := actual_marked_written_gradient_square_on_same_chart G w ws p x px ς hς sy (pos p) mark'
  change dot (F.actualOwnScalarGradient v x) (F.actualOwnScalarGradient v x)=sq3 (D v) at va
  change dot (G.actualOwnScalarGradient w x) (G.actualOwnScalarGradient w x)=sq3 (D w) at wa
  unfold ActualC30RMarkedSpinLift.markedSameSpinBookCost
  change _=Ractual S e X (D t) b (v x) (w x) (D v) (D w)+
    ((F.markedSameSpinBookSource τ R ψ x+J.divergence x-
      (4*dot (F.actualOwnScalarGradient v x) (F.actualOwnScalarGradient v x)+R x/2*(v x)^2))+
      (G.markedSameSpinBookSource υ R ζ x+K.divergence x-
        (4*dot (G.actualOwnScalarGradient w x) (G.actualOwnScalarGradient w x)+R x/2*(w x)^2)))
  rw [va,wa]
  rw [mul_add (R x/2)] at sc
  linarith only [sc]

#print axioms actual_marked_written_gradient_square_on_same_chart
#print axioms actual_paired_same_two_physical_spin_books_subtract
end
end EMClassification.Tod3.SwitchedFlux