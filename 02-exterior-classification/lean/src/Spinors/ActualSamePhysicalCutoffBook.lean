import integration_tod3.PairedFluxActualGenuineTestBoundaryPairing
import integration_tod3.RestActualSpatialGlobalCompactStokes

/-! Subtract the scalar switch before exhaustion, as in C30R
L4924–4948. The identity has exactly one residual boundary term:
the cutoff derivative contracted with the same scalar current
minus the two true spin currents. This is a genuine compact test
on the physical domain, with its original Riemannian measure. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinClifford RestHarmonic
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def actualPhysicalPairedBulk
    (W : ActualWrittenSwitchedField A) (J K : RestActualSpatialDivergenceField A)
    (src : M→ℝ) (x : M) : ℝ :=
  src x+(J.divergence x+K.divergence x)-W.readIntrinsic x

def actualPhysicalPairedCutoffBoundary
    (W : ActualWrittenSwitchedField A) (J K : RestActualSpatialDivergenceField A)
    (c : M→ℝ) (x : M) : ℝ :=
  W.cutoffDerivativePairing c x-(J.pairing c x+K.pairing c x)

theorem actual_real_vector_test_integrable
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] [T2Space M] [LocallyCompactSpace M]
    (J : RestActualSpatialDivergenceField A) (c : M→ℝ) (cs : restActualSpatialWrittenSmooth A c)
    (cK : HasCompactSupport c) :
    Integrable (J.cutoff c cs).divergence A.volume ∧ Integrable (J.pairing c) A.volume := by
  let : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  have hs (x : M) (hx : x∉tsupport c) : J.pairing c x=0 := by
    have E := J.cutoff_zero_off_tsupport c cs x hx
    change c x*J.divergence x+J.pairing c x=0 at E
    simpa only [image_eq_zero_of_notMem_tsupport hx,zero_mul,zero_add] using E
  have P (f : M→ℝ) (off : ∀ x∉tsupport c,f x=0) : HasCompactSupport f := by
    refine cK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport _))
    intro x hx
    by_contra y
    exact hx (off x y)
  exact ⟨(J.cutoff c cs).divContinuous.integrable_of_hasCompactSupport
    (P _ (J.cutoff_zero_off_tsupport c cs)),
    (J.pairing_continuous c cs).integrable_of_hasCompactSupport (P _ hs)⟩

theorem actual_physical_spin_minus_switch_compact_book
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [T2Space M] [SecondCountableTopology M]
    [NormalSpace M] [SigmaCompactSpace M] [LocallyCompactSpace M]
    [ChartedSpace SpaceModel M] [IsManifold CutModel ∞ M]
    (W : ActualWrittenSwitchedField A) (J K : RestActualSpatialDivergenceField A)
    (src : M→ℝ) (c : M→ℝ) (cs : restActualSpatialWrittenSmooth A c) (cK : HasCompactSupport c)
    (sourceI : Integrable (fun x=>c x*src x) A.volume)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (pos : ∀ p y,y∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v) :
    Integrable (fun x=>c x*actualPhysicalPairedBulk W J K src x) A.volume ∧
      (∫ x,c x*actualPhysicalPairedBulk W J K src x ∂A.volume)=
        (∫ x,c x*src x ∂A.volume)+(∫ x,actualPhysicalPairedCutoffBoundary W J K c x ∂A.volume) := by
  let J' := (J.cutoff c cs).divergence
  let K' := (K.cutoff c cs).divergence
  let W' := W.physicalWeightedAt c
  let B := actualPhysicalPairedCutoffBoundary W J K c
  let R := fun x=>c x*src x
  have j0 : (∫ x,J' x ∂A.volume)=0 := J.native_global_compact_test compatible c cs cK
  have k0 : (∫ x,K' x ∂A.volume)=0 := K.native_global_compact_test compatible c cs cK
  obtain ⟨wI,w0⟩ := W.actual_global_physical_compact_switch_test compatible c cs cK pos
  obtain ⟨jI,jPI⟩ := actual_real_vector_test_integrable J c cs cK
  obtain ⟨kI,kPI⟩ := actual_real_vector_test_integrable K c cs cK
  change Integrable W' A.volume at wI
  change (∫ x,W' x ∂A.volume)=0 at w0
  change Integrable J' A.volume at jI
  change Integrable K' A.volume at kI
  have RS : Integrable R A.volume := sourceI
  have BI : Integrable B A.volume :=
    (W.actual_cutoffDerivativePairing_integrable c cs cK).sub (jPI.add kPI)
  have E : (fun x=>c x*actualPhysicalPairedBulk W J K src x)=
      (fun x=>R x+(J' x+K' x)-W' x+B x) := by
    funext x
    change c x*(src x+(J.divergence x+K.divergence x)-W.readIntrinsic x)=
      c x*src x+((c x*J.divergence x+J.pairing c x)+(c x*K.divergence x+K.pairing c x))-
        (c x*W.readIntrinsic x+W.cutoffDerivativePairing c x)+
          (W.cutoffDerivativePairing c x-(J.pairing c x+K.pairing c x))
    ring
  rw [E]
  refine ⟨((RS.add (jI.add kI)).sub wI).add BI,?_⟩
  change (∫ x,R x+(J' x+K' x)-W' x+B x ∂A.volume)=
    (∫ x,R x ∂A.volume)+(∫ x,B x ∂A.volume)
  calc
    _ = (∫ x,R x+(J' x+K' x)-W' x ∂A.volume)+(∫ x,B x ∂A.volume) :=
      integral_add ((RS.add (jI.add kI)).sub wI) BI
    _ = ((∫ x,R x+(J' x+K' x) ∂A.volume)-(∫ x,W' x ∂A.volume))+
        (∫ x,B x ∂A.volume) :=
      congrArg (fun u : ℝ=>u+(∫ x,B x ∂A.volume)) (integral_sub (RS.add (jI.add kI)) wI)
    _ = ((∫ x,R x ∂A.volume)+(∫ x,J' x+K' x ∂A.volume)-(∫ x,W' x ∂A.volume))+
        (∫ x,B x ∂A.volume) :=
      congrArg (fun u : ℝ=>u-(∫ x,W' x ∂A.volume)+(∫ x,B x ∂A.volume))
        (integral_add RS (jI.add kI))
    _ = ((∫ x,R x ∂A.volume)+((∫ x,J' x ∂A.volume)+(∫ x,K' x ∂A.volume))-
        (∫ x,W' x ∂A.volume))+(∫ x,B x ∂A.volume) :=
      congrArg (fun u : ℝ=>(∫ x,R x ∂A.volume)+u-(∫ x,W' x ∂A.volume)+(∫ x,B x ∂A.volume))
        (integral_add jI kI)
    _ = _ := by rw [j0,k0,w0,add_zero,add_zero,sub_zero]

#print axioms actual_real_vector_test_integrable
#print axioms actual_physical_spin_minus_switch_compact_book
end
end EMClassification.Tod3.SwitchedFlux