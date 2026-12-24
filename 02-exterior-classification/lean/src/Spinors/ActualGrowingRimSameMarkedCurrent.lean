import integration_tod3.SpinActualDistinguishedHeightCancellation
import integration_tod3.SpinActualCompactPairedTailCancellation

/-! C30R L4937–45. At the physical growing rim the two tested
currents are evaluated in the very same h-raised height direction.
The derivative of U comes from the genuine squared-amplitude germ,
not a separate premise on the derivative of the trace. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix SpinClifford SpinRegularization
  PairedGeometry RestHarmonic SwitchedFlux SpinRigidity
open scoped Topology ContDiff BigOperators Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

theorem actual_native_growing_square_germ_gradient
    (h : SpatialCov2) (z : SpaceModel→Spin) (L : SpaceModel→ℝ) (y : SpaceModel)
    (germ : (fun w=>sqSpin (z w))=ᶠ[𝓝 y](fun w=>(L w)^2))
    (Ld : DifferentiableAt ℝ L y) :
    actualNativeFrameD h (fun w=>sqSpin (z w)) y=
      (2*L y) • actualNativeFrameD h L y := by
  have E := germ.fderiv_eq (𝕜:=ℝ)
  have D := (Ld.hasFDerivAt.mul Ld.hasFDerivAt).fderiv
  change fderiv ℝ (fun w=>L w*L w) y=
    L y • fderiv ℝ L y+L y • fderiv ℝ L y at D
  rw [show (fun w=>L w*L w)=(fun w=>(L w)^2) from funext (fun w=>(pow_two _).symm)] at D
  have P (i : Ix3) :
      normCutSpatialPartial (fun w=>sqSpin (z w)) y i=(2*L y)*normCutSpatialPartial L y i := by
    unfold normCutSpatialPartial
    rw [E,D]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    ring
  unfold actualNativeFrameD actualNativeFrameCovector
  rw [show normCutSpatialPartial (fun w=>sqSpin (z w)) y=
    (2*L y) • normCutSpatialPartial L y from funext P,Matrix.mulVec_smul]

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def markedSpinWrittenUnoriented
    (F : ActualC30RMarkedSpinLift A) (ψ : ∀ x,F.PhysicalFiber x) (p : M) (σ : ℝ)
    (w : SpaceModel) : Spin :=
  nativeSpinQAction (nativeSpinQConj (actualSpinSignQuaternion σ)) (F.writtenSection ψ p w)

theorem actual_marked_unoriented_spin_reads_same_growing_square
    (F : ActualC30RMarkedSpinLift A) (ψ : ∀ x,F.PhysicalFiber x)
    (p : M) (y : SpaceModel) (hy : y∈(A.chart p).target)
    (σ : ℝ) (hσ : σ=1 ∨ σ= -1) :
    sqSpin (markedSpinWrittenUnoriented F ψ p σ y)=F.squaredNorm (ψ ((A.chart p).symm y)) := by
  let Q := actualSpinSignQuaternion σ
  have Qu := (actual_spin_sign_quaternion_reads_oriented_rotation σ hσ).1
  have E : nativeSpinQAction Q (markedSpinWrittenUnoriented F ψ p σ y)=F.writtenSection ψ p y :=
    (actual_c30r_spin_quaternion_inverse_action Q Qu (F.writtenSection ψ p y)).1
  rw [F.squaredNorm_writtenSection ψ p y hy,←E,actual_c30r_spin_quaternion_norm,Qu,one_mul]

theorem actual_marked_growing_rim_current_exact_same_book
    (F G : ActualC30RMarkedSpinLift A) (τ υ t s Λ : M→ℝ)
    (ψ : ∀ x,F.PhysicalFiber x) (ζ : ∀ x,G.PhysicalFiber x)
    (Ψ : F.SmoothSection ψ) (Z : G.SmoothSection ζ)
    (τS : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x)
    (υS : ActualC30RMarkedSpinLift.SmoothRealScalar A υ) (υ₀ : ∀ x,0<υ x)
    (ts : restActualSpatialWrittenSmooth A t) (ss : restActualSpatialWrittenSmooth A s)
    (E ZF : RestActualSpatialDivergenceField A)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (p x : M) (px : x∈(A.chart p).source) (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (mark : F.coframe p=ᶠ[𝓝 (A.chart p x)](fun w=>actualPhysicalOrientedSpinCoframe σ (A.metric p w)))
    (off : x∉G.sectionSupport ζ)
    (sqGerm : (fun w=>F.squaredNorm (ψ ((A.chart p).symm w)))=ᶠ[𝓝 (A.chart p x)]
      (fun w=>(Λ ((A.chart p).symm w))^2))
    (Λd : DifferentiableAt ℝ (Λ ∘ (A.chart p).symm) (A.chart p x)) :
    let v := F.markedPhysicalSpinRegularizer τ ψ
    let w := G.markedPhysicalSpinRegularizer υ ζ
    let J := F.markedSpinEnergyDivergenceField τ ψ τS τ₀ Ψ smooth sym
    let K := G.markedSpinEnergyDivergenceField υ ζ υS υ₀ Z smooth sym
    let W := actualPairedWrittenPhysicalSwitch v w t
      (F.actual_marked_positive_regularizer_written_smooth τ ψ τS τ₀ Ψ).1
      (G.actual_marked_positive_regularizer_written_smooth υ ζ υS υ₀ Z).1 ts E ZF sym tr
    let y := A.chart p x
    let z := markedSpinWrittenUnoriented F ψ p σ
    let d := actualNativeFrameD (A.metric p) (s ∘ (A.chart p).symm) y
    let dΛ := dot d (actualNativeFrameD (A.metric p) (Λ ∘ (A.chart p).symm) y)
    sqSpin (z y)=(Λ x)^2 ∧ (v x)^2=(f ((Λ x)^2) (τ x))^2 ∧ (w x)^2=υ x ∧
      actualPhysicalPairedCutoffBoundary W J K s x=
        pairedNormalFlux ((v x)^2) ((w x)^2) (t x) (E.pairing s x) (ZF.pairing s x)-
          (1/(f (sqSpin (z y)) (τ x))^2)*
            (2*Λ x*dΛ+2*hRe (clV d (actualNativeCovariantDirac (A.metric p) z y)) (z y)) := by
  intro v w J K W y z d dΛ
  let c := A.chart p
  let L := Λ ∘ c.symm
  have yT : y∈c.target := c.map_source px
  have xy : c.symm y=x := c.left_inv px
  have G' : (fun a=>sqSpin (z a))=ᶠ[𝓝 y](fun a=>(L a)^2) := by
    filter_upwards [c.open_target.eventually_mem yT,sqGerm] with a ha hi
    exact (actual_marked_unoriented_spin_reads_same_growing_square F ψ p a ha σ hσ).trans hi
  have S : sqSpin (z y)=(Λ x)^2 := by
    have R := G'.eq_of_nhds
    change sqSpin (z y)=(Λ (c.symm y))^2 at R
    rwa [xy] at R
  have V : F.squaredNorm (ψ x)=(Λ x)^2 := by
    have R := sqGerm.eq_of_nhds
    change F.squaredNorm (ψ (c.symm y))=(Λ (c.symm y))^2 at R
    rwa [xy] at R
  have V' : (v x)^2=(f ((Λ x)^2) (τ x))^2 := by
    unfold v ActualC30RMarkedSpinLift.markedPhysicalSpinRegularizer
    rw [V]
  have zero : ζ x=G.realZero x := not_ne_iff.mp (fun h=>off (subset_closure h))
  have W' : (w x)^2=υ x := by
    unfold w ActualC30RMarkedSpinLift.markedPhysicalSpinRegularizer
    rw [zero,G.squaredNorm_realZero,source_f_square,zero_add,Real.sqrt_sq (υ₀ x).le]
  have K0 : K.pairing s x=0 := by
    unfold RestActualSpatialDivergenceField.pairing
    change (fderiv ℝ (s ∘ (A.chart x).symm) (A.chart x x))
      (G.markedSpinEnergyVector υ ζ x (A.chart x x))=0
    rw [G.actual_markedEnergyVector_zero_off_physical_spin_support υ ζ Z (A.memSource x) off,map_zero]
  have J' := actual_marked_spin_height_current_is_same_physical_pairing F τ s ψ Ψ τS τ₀ ss smooth sym pos p x px σ hσ mark
  change J.pairing s x=actualNativeRegSpinA z (τ ∘ c.symm) y*
    (dot d (actualNativeFrameD (A.metric p) (fun a=>sqSpin (z a)) y)+
      2*hRe (clV d (actualNativeCovariantDirac (A.metric p) z y)) (z y)) at J'
  rw [actual_native_growing_square_germ_gradient (A.metric p) z L y G' Λd] at J'
  have A' : actualNativeRegSpinA z (τ ∘ c.symm) y=1/(f (sqSpin (z y)) (τ x))^2 := by
    unfold actualNativeRegSpinA actualNativeRegSpinF
    rw [Function.comp_apply,xy]
  have Dot : dot d ((2*L y) • actualNativeFrameD (A.metric p) L y)=2*Λ x*dΛ := by
    have Y : L y=Λ x := congrArg Λ xy
    rw [Y]
    simp only [dΛ,L,dot,Pi.smul_apply,smul_eq_mul]
    ring
  rw [A',Dot] at J'
  have Wread := actual_paired_physical_height_scalar_read_in_native_coordinates v w t s
    (F.actual_marked_positive_regularizer_written_smooth τ ψ τS τ₀ Ψ).1
    (G.actual_marked_positive_regularizer_written_smooth υ ζ υS υ₀ Z).1 ts E ZF sym tr x
  exact ⟨S,V',W',by
    unfold actualPhysicalPairedCutoffBoundary
    rw [show W.cutoffDerivativePairing s x=_ from Wread,J',K0,add_zero]⟩

#print axioms actual_native_growing_square_germ_gradient
#print axioms actual_marked_unoriented_spin_reads_same_growing_square
#print axioms actual_marked_growing_rim_current_exact_same_book
end
end EMClassification.Tod3.SpinEnd