import integration_tod3.SpinActualASingleSequenceOfGenuineDiracSectionsAndOnePricePowersBothOriginalGeometricRigidityOutputsOnAllCores
import integration_tod3.SpinActualOriginalHalfCertifiesAmbientCore

namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinRegularization SpinEnd PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6300000

variable {M:Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  [SecondCountableTopology M] [T2Space M] [LocallyCompactSpace M] {A:ActualSpatialMetricAtlas M}

def actualOneOriginalPhysicalGrowingJetPrice
    (F:ActualC30RMarkedSpinLift A) (W:ActualOneOriginalGrowingDiracSequence F)
    (S:M→ActualPairSlot) (electric shift:M→SpaceModel→Tangent) (phase:M→SpaceModel→ℝ) (Q:M→NativeSpinQuaternion)
    (p:M) (n:ℕ) (y:SpaceModel):ℝ:=
  let z:=fun w=>nativeSpinQAction (nativeSpinQConj (Q p)) (F.writtenSection (W.ψ n) p w)
  let t:=fun w=>W.τ n ((A.chart p).symm w)
  let E:=actualOriginalCorePairedFluxElectric (A:=A) S electric p (shift p) (phase p) y
  ∑k:Ix3,sqSpin (actualNativeNormalizedPlusJet (A.metric p) z t y E k)

theorem actual_spin_one_positive_mass_on_one_fixed_original_shell_and_one_global_integral_account_produce_all_necessary_spatial_Dirac_core_estimates
    (F:ActualC30RMarkedSpinLift A) (W:ActualOneOriginalGrowingDiracSequence F)
    (S:M→ActualPairSlot) (electric shift:M→SpaceModel→Tangent) (phase:M→SpaceModel→ℝ) (Q:M→NativeSpinQuaternion)
    (unit:∀p,nativeSpinQNorm (Q p)=1)
    (coef:∀p k,ContDiffOn ℝ ∞ (fun y=>actualOriginalCorePairedFluxElectric (A:=A) S electric p (shift p) (phase p) y k) (A.chart p).target)
    (conn:IsPreconnected (univ:Set M)) (J:Set M) (compact:IsCompact J)
    (γ:ℝ) (positive:0<γ) (mass:∀ᶠ n in atTop,γ≤F.actualGrowingCoreUnscaledL2 (A.volume.restrict J) (W.τ n) (W.ψ n))
    (price:∀n x,0≤W.price n x) (integ:∀n,Integrable (W.price n) A.volume)
    (lim:Tendsto (fun n=>∫x,W.price n x ∂A.volume) atTop (𝓝 0))
    (weight:M→ℝ) (wc:Continuous weight) (dc:Continuous (fun x=>defectQuadratic (S x)))
    (defect:∀n x,(F.markedPhysicalSpinRegularizer (W.τ n) (W.ψ n) x)^2*defectQuadratic (S x)≤weight x*W.price n x)
    (K:ℝ) (k0:0≤K) (energy:∀p n y,y∈(A.chart p).target→
      actualOneOriginalPhysicalGrowingJetPrice F W S electric shift phase Q p n y≤K*W.price n ((A.chart p).symm y))
    (x:M):Nonempty (ActualOneOriginalDiracSequenceCoreAt F W S electric x) := by
  classical
  let _ : IsLocallyFiniteMeasure A.volume:=A.volume_locallyFinite
  obtain ⟨G,hx,both⟩:=actual_original_side_core_contains_same_fixed_compact_annulus A univ isOpen_univ conn x (mem_univ x) J ∅ compact isCompact_empty (subset_univ _) (empty_subset _)
  have anchor:J⊆G.core:=subset_union_left.trans both
  let _ : Fintype G.I:=G.finite
  let idx:Fin (Fintype.card G.I)≃G.I:=(Fintype.equivFin _).symm
  obtain ⟨y,_,mx⟩:=G.coreClosureCompact.exists_isMaxOn (f:=weight) ⟨x,subset_closure hx⟩ wc.continuousOn
  have l:Tendsto (fun n=>∫v in G.core,W.price n v ∂A.volume) atTop (𝓝 0):=by
    apply squeeze_zero (fun n=>integral_nonneg (price n)) _ lim
    intro n
    rw [←setIntegral_univ (f:=W.price n) (μ:=A.volume)]
    exact setIntegral_mono_set (integ n).integrableOn (ae_of_all _ (price n)) (ae_of_all _ (subset_univ _))
  have lower:∀ᶠ n in atTop,γ≤F.actualGrowingCoreUnscaledL2 (A.volume.restrict G.core) (W.τ n) (W.ψ n):=by
    filter_upwards [mass] with n hn
    apply hn.trans
    apply Real.sqrt_le_sqrt
    let a:=F.actualGrowingCoreAmplitude (W.τ n) (W.ψ n)
    have amp:Continuous a:=by
      have z:=F.actual_marked_normalized_spinor_smooth (W.τ n) (W.ψ n) (W.τSmooth n) (W.τPos n) (W.smooth n)
      exact Real.continuous_sqrt.comp (F.physical_squaredNorm_continuous_from_native_tests _ (fun p j=>(z p j).continuousOn))
    have i:IntegrableOn (fun z=>(a z)^2) G.core A.volume:=((amp.pow 2).continuousOn.integrableOn_compact G.coreClosureCompact).mono_set subset_closure
    exact setIntegral_mono_set i (ae_of_all _ (fun z=>sq_nonneg (a z))) (ae_of_all _ anchor)
  refine ⟨{
    U:=G.core
    contains:=hx
    op:=G.coreOpen
    joins:=G.coreConnected
    compact:=G.coreClosureCompact
    n:=Fintype.card G.I
    point:=fun i=>G.center (idx i)
    a:=fun i=>G.a (idx i)
    b:=fun i=>G.b (idx i)
    c:=fun i=>G.c (idx i)
    length:=fun i=>G.L (idx i)
    positive:=fun i=>G.width (idx i)
    closed:=fun i=>G.closedInAmbient (idx i)
    inside:=fun i=>G.openInCore (idx i)
    cover:=?_
    shift:=fun i=>shift (G.center (idx i)).val
    phase:=fun i=>phase (G.center (idx i)).val
    coef:=fun i=>coef (G.center (idx i)).val
    Q:=fun i=>Q (G.center (idx i)).val
    Qunit:=fun i=>unit (G.center (idx i)).val
    density:=fun n v _=>price n v
    integrable:=fun n=>(integ n).integrableOn
    vanishing:=l
    A0:=max 0 (weight y)
    A0nonneg:=le_max_left _ _
    watch:=dc.continuousOn
    defect:=fun n z hz=>(defect n z).trans (mul_le_mul_of_nonneg_right ((mx (subset_closure hz)).trans (le_max_right _ _)) (price n _))
    γ:=γ
    γpos:=positive
    anchored:=lower
    A1:=K
    A1nonneg:=k0
    jet:=?_ }⟩
  · intro v
    obtain ⟨a,ha⟩:=G.coversCore v.val v.property
    exact ⟨idx.symm a,by simpa only [idx.apply_symm_apply] using ha⟩
  · intro i n v hv
    apply energy
    apply G.closedInAmbient (idx i)
    exact ⟨actualSpaceCubeCL v,⟨⟨⟨hv.1.1.1.le,hv.1.1.2.le⟩,⟨hv.1.2.1.le,hv.1.2.2.le⟩⟩,⟨hv.2.1.le,hv.2.2.le⟩⟩,actualSpaceCubeCL.symm_apply_apply v⟩

#print axioms actual_spin_one_positive_mass_on_one_fixed_original_shell_and_one_global_integral_account_produce_all_necessary_spatial_Dirac_core_estimates
end
end EMClassification.Tod3.SpinClifford