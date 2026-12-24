import integration_tod3.SpinActualGrowingRimPhysicalLimit
import integration_tod3.SpinActualOneSidedPhysicalTransportPrice

/-! The growing truncation on a physical section without compact
faces: the absent side is exactly zero even at the scalar rim.
The unreflected spin current is the same true current used in
the interior identity. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford SpinRegularization
  PairedGeometry RestHarmonic SwitchedFlux SpinRigidity
open scoped Topology ContDiff BigOperators Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_unreflected_growing_rim_exact_same_marked_book
    (F : ActualC30RMarkedSpinLift A) (τ t s Λ : M→ℝ)
    (ψ : ∀ x,F.PhysicalFiber x) (Ψ : F.SmoothSection ψ)
    (τS : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x)
    (ts : restActualSpatialWrittenSmooth A t) (ss : restActualSpatialWrittenSmooth A s)
    (E Z : RestActualSpatialDivergenceField A)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (p x : M) (px : x∈(A.chart p).source) (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (mark : F.coframe p=ᶠ[𝓝 (A.chart p x)](fun w=>actualPhysicalOrientedSpinCoframe σ (A.metric p w)))
    (sqGerm : (fun w=>F.squaredNorm (ψ ((A.chart p).symm w)))=ᶠ[𝓝 (A.chart p x)]
      (fun w=>(Λ ((A.chart p).symm w))^2))
    (Λd : DifferentiableAt ℝ (Λ ∘ (A.chart p).symm) (A.chart p x)) :
    let v := F.markedPhysicalSpinRegularizer τ ψ
    let J := F.markedSpinEnergyDivergenceField τ ψ τS τ₀ Ψ smooth sym
    let K := actualZeroSpatialDivergenceField A
    let W := actualPairedWrittenPhysicalSwitch v (fun _=>0) t
      (F.actual_marked_positive_regularizer_written_smooth τ ψ τS τ₀ Ψ).1
      (fun _=>contDiffOn_const) ts E Z sym tr
    let y := A.chart p x
    let z := markedSpinWrittenUnoriented F ψ p σ
    let d := actualNativeFrameD (A.metric p) (s ∘ (A.chart p).symm) y
    let dΛ := dot d (actualNativeFrameD (A.metric p) (Λ ∘ (A.chart p).symm) y)
    sqSpin (z y)=(Λ x)^2 ∧ (v x)^2=(f ((Λ x)^2) (τ x))^2 ∧
      actualPhysicalPairedCutoffBoundary W J K s x=
        pairedNormalFlux ((v x)^2) 0 (t x) (E.pairing s x) (Z.pairing s x)-
          (1/(f (sqSpin (z y)) (τ x))^2)*
            (2*Λ x*dΛ+2*hRe (clV d (actualNativeCovariantDirac (A.metric p) z y)) (z y)) := by
  intro v J K W y z d dΛ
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
  have K0 : K.pairing s x=0 := by
    unfold RestActualSpatialDivergenceField.pairing
    change (fderiv ℝ (s ∘ (A.chart x).symm) (A.chart x x)) 0=0
    exact map_zero _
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
  have Wread := actual_paired_physical_height_scalar_read_in_native_coordinates v (fun _=>0) t s
    (F.actual_marked_positive_regularizer_written_smooth τ ψ τS τ₀ Ψ).1
    (fun _=>contDiffOn_const) ts E Z sym tr x
  refine ⟨S,V',?_⟩
  unfold actualPhysicalPairedCutoffBoundary
  rw [show W.cutoffDerivativePairing s x=_ from Wread,J',K0,add_zero,zero_pow (by decide : (2:ℕ)≠0)]

theorem actual_unreflected_growing_true_rim_boundary_limit
    {I : Type*} {l : Filter I}
    (F : ActualC30RMarkedSpinLift A) (τ t s Λ : M→ℝ)
    (ψ : ∀ x,F.PhysicalFiber x) (Ψ : F.SmoothSection ψ)
    (τS : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x)
    (ts : restActualSpatialWrittenSmooth A t) (ss : restActualSpatialWrittenSmooth A s)
    (E Z : RestActualSpatialDivergenceField A)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (p x : I→M) (σ : I→ℝ)
    (germ : ∀ᶠ k in l,x k∈(A.chart (p k)).source ∧ (σ k=1 ∨ σ k= -1) ∧
      F.coframe (p k)=ᶠ[𝓝 (A.chart (p k) (x k))]
        (fun y=>actualPhysicalOrientedSpinCoframe (σ k) (A.metric (p k) y)))
    (sqGerm : ∀ᶠ k in l,(fun w=>F.squaredNorm (ψ ((A.chart (p k)).symm w)))=ᶠ[𝓝 (A.chart (p k) (x k))]
      (fun w=>(Λ ((A.chart (p k)).symm w))^2))
    (Λd : ∀ᶠ k in l,DifferentiableAt ℝ (Λ ∘ (A.chart (p k)).symm) (A.chart (p k) (x k)))
    (Λlim : Tendsto (Λ ∘ x) l atTop) (τlim : Tendsto (τ ∘ x) l (𝓝 0))
    (tb : ∀ᶠ k in l,t (x k)≤4/5)
    (B Cp Cm H : ℝ) (B₀ : 0≤B)
    (ep : ∀ᶠ k in l,|E.pairing s (x k)-Z.pairing s (x k)/2|≤Cp)
    (em : ∀ᶠ k in l,|E.pairing s (x k)+Z.pairing s (x k)/2|≤Cm) :
    let P := fun k=>A.chart (p k)
    let h := fun k=>A.metric (p k)
    let y := fun k=>P k (x k)
    let d := fun k=>actualNativeFrameD (h k) (s ∘ (P k).symm) (y k)
    let dΛ := fun k=>dot (d k) (actualNativeFrameD (h k) (Λ ∘ (P k).symm) (y k))
    let z := fun k=>markedSpinWrittenUnoriented F ψ (p k) (σ k)
    let v := F.markedPhysicalSpinRegularizer τ ψ
    let J := F.markedSpinEnergyDivergenceField τ ψ τS τ₀ Ψ smooth sym
    let K := actualZeroSpatialDivergenceField A
    let W := actualPairedWrittenPhysicalSwitch v (fun _=>0) t
      (F.actual_marked_positive_regularizer_written_smooth τ ψ τS τ₀ Ψ).1
      (fun _=>contDiffOn_const) ts E Z sym tr
    (∀ᶠ k in l,|dΛ k/Λ (x k)|≤H) →
    Tendsto (fun k=>Λ (x k)*(E.pairing s (x k)-Z.pairing s (x k)/2)-dΛ k) l (𝓝 0) →
    (∀ᶠ k in l,dot (d k) (d k)≤B^2) →
    Tendsto (fun k=>Real.sqrt (sqSpin (actualNativeCovariantDirac (h k) (z k) (y k)))) l (𝓝 0) →
    Tendsto (fun k=>actualPhysicalPairedCutoffBoundary W J K s (x k)) l (𝓝 0) := by
  intro P h y d dΛ z v J K W dlog er ds dir
  have read : ∀ᶠ k in l,sqSpin (z k (y k))=(Λ (x k))^2 ∧
      (v (x k))^2=(f ((Λ (x k))^2) (τ (x k)))^2 ∧
      actualPhysicalPairedCutoffBoundary W J K s (x k)=
        pairedNormalFlux ((v (x k))^2) 0 (t (x k)) (E.pairing s (x k)) (Z.pairing s (x k))-
          (1/(f (sqSpin (z k (y k))) (τ (x k)))^2)*
            (2*Λ (x k)*dΛ k+2*hRe (clV (d k) (actualNativeCovariantDirac (h k) (z k) (y k))) (z k (y k))) := by
    filter_upwards [germ,sqGerm,Λd] with k g S D
    exact actual_unreflected_growing_rim_exact_same_marked_book F τ t s Λ ψ Ψ τS τ₀ ts ss E Z
      sym pos tr smooth (p k) (x k) g.1 (σ k) g.2.1 g.2.2 S D
  have T := actual_growing_full_height_difference_tends_zero (Λ ∘ x) (τ ∘ x)
    (fun k=>(v (x k))^2) (fun _=>0) (t ∘ x) (fun k=>E.pairing s (x k))
    (fun k=>Z.pairing s (x k)) dΛ (fun k=>z k (y k)) (fun k=>actualNativeCovariantDirac (h k) (z k) (y k)) d
    Λlim τlim tendsto_const_nhds tb (Eventually.of_forall fun _=>le_rfl)
    (read.mono fun _ q=>⟨q.1,q.2.1⟩) (Eventually.of_forall fun k=>τ₀ (x k)) Cp Cm B H B₀ ep em dlog er ds dir
  exact T.congr' (read.mono fun _ q=>q.2.2.symm)

#print axioms actual_unreflected_growing_rim_exact_same_marked_book
#print axioms actual_unreflected_growing_true_rim_boundary_limit
end
end EMClassification.Tod3.SpinEnd