import integration_tod3.RecoveryActualOpenCoreProducesDevelopingSpinAtEveryPoint

namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinRegularization SpinEnd PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5900000

variable {M:Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  [SecondCountableTopology M] [T2Space M] [LocallyCompactSpace M] {A:ActualSpatialMetricAtlas M}

structure ActualOneOriginalGrowingDiracSequence (F:ActualC30RMarkedSpinLift A) where
  τ:ℕ→M→ℝ
  τSmooth:∀n,ActualC30RMarkedSpinLift.SmoothRealScalar A (τ n)
  τPos:∀n x,0<τ n x
  ψ:ℕ→(∀x,F.PhysicalFiber x)
  smooth:∀n,F.SmoothSection (ψ n)
  price:ℕ→M→ℝ
  measurable:∀n,Measurable (price n)

def actualOriginalCorePairedFluxElectric (S:M→ActualPairSlot) (electric:M→SpaceModel→Tangent)
    (p:M) (X:SpaceModel→Tangent) (β:SpaceModel→ℝ) (y:SpaceModel):Tangent:=
  EPlus (S ((A.chart p).symm y)) (electric p y) (X y) (β y)

structure ActualOneOriginalDiracSequenceCoreAt
    (F:ActualC30RMarkedSpinLift A) (W:ActualOneOriginalGrowingDiracSequence F)
    (S:M→ActualPairSlot) (electric:M→SpaceModel→Tangent) (x:M) where
  U:Set M
  contains:x∈U
  op:IsOpen U
  joins:IsPreconnected U
  compact:IsCompact (closure U)
  n:ℕ
  point:Fin n→U
  a:Fin n→ℝ
  b:Fin n→ℝ
  c:Fin n→ℝ
  length:Fin n→ℝ
  positive:∀i,0<length i
  closed:∀i,actualSpaceCubeCL.symm '' actualClosedCube (a i) (b i) (c i) (length i)⊆(A.chart (point i).val).target
  inside:∀i,A.physicalImage (point i).val (actualSpaceCubeCL ⁻¹' actualOpenCube (a i) (b i) (c i) (length i))⊆U
  cover:∀z:U,∃i,z.val∈A.physicalImage (point i).val (actualSpaceCubeCL ⁻¹' actualOpenCube (a i) (b i) (c i) (length i))
  shift:Fin n→SpaceModel→Tangent
  phase:Fin n→SpaceModel→ℝ
  coef:∀i k,ContDiffOn ℝ ∞ (fun y=>actualOriginalCorePairedFluxElectric (A:=A) S electric (point i).val (shift i) (phase i) y k) (A.chart (point i).val).target
  Q:Fin n→NativeSpinQuaternion
  Qunit:∀i,nativeSpinQNorm (Q i)=1
  density:∀m x,x∈U→0≤W.price m x
  integrable:∀m,IntegrableOn (W.price m) U A.volume
  vanishing:Tendsto (fun m=>∫x in U,W.price m x ∂A.volume) atTop (𝓝 0)
  A0:ℝ
  A0nonneg:0≤A0
  watch:ContinuousOn (fun z=>defectQuadratic (S z)) U
  defect:∀m z,z∈U→(F.markedPhysicalSpinRegularizer (W.τ m) (W.ψ m) z)^2*defectQuadratic (S z)≤A0*W.price m z
  γ:ℝ
  γpos:0<γ
  anchored:∀ᶠ m in atTop,γ≤F.actualGrowingCoreUnscaledL2 (A.volume.restrict U) (W.τ m) (W.ψ m)
  A1:ℝ
  A1nonneg:0≤A1
  jet:∀i m y,actualSpaceCubeCL y∈actualOpenCube (a i) (b i) (c i) (length i)→
    let z:=fun w=>nativeSpinQAction (nativeSpinQConj (Q i)) (F.writtenSection (W.ψ m) (point i).val w)
    let t:=fun w=>W.τ m ((A.chart (point i).val).symm w)
    let E:=actualOriginalCorePairedFluxElectric (A:=A) S electric (point i).val (shift i) (phase i) y
    (∑k:Ix3,sqSpin (actualNativeNormalizedPlusJet (A.metric (point i).val) z t y E k))≤A1*W.price m ((A.chart (point i).val).symm y)

theorem actual_spin_one_sequence_and_its_original_measured_price_erase_the_true_fields_everywhere_and_produce_the_positive_improved_spin_after_electric_identification
    (F:ActualC30RMarkedSpinLift A) (W:ActualOneOriginalGrowingDiracSequence F)
    (S:M→ActualPairSlot) (electric:M→SpaceModel→Tangent) (u:M→ℝ)
    (sy:∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i)
    (po:∀p y,y∈(A.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (cores:∀x,Nonempty (ActualOneOriginalDiracSequenceCoreAt F W S electric x)):
    (∀x,(S x).K₂=0 ∧ (S x).E₁=0 ∧ (S x).B₁=0 ∧ (S x).c=0 ∧ (S x).magnetic=0) ∧
      ((∀p y,y∈(A.chart p).target→electric p y=actualNativeFrameD (A.metric p) (u ∘ (A.chart p).symm) y)→
        ∀x,Nonempty (Recovery.ActualLocalImprovedLimitAtPoint A u x)) := by
  classical
  have localBoth (x:M):
      ((S x).K₂=0 ∧ (S x).E₁=0 ∧ (S x).B₁=0 ∧ (S x).c=0 ∧ (S x).magnetic=0) ∧
      ((∀p y,y∈(A.chart p).target→electric p y=actualNativeFrameD (A.metric p) (u ∘ (A.chart p).symm) y)→Nonempty (Recovery.ActualLocalImprovedLimitAtPoint A u x)):=by
    obtain ⟨C⟩:=cores x
    let _ : Nonempty C.U:=⟨⟨x,C.contains⟩⟩
    let _ : PreconnectedSpace C.U:=isPreconnected_iff_preconnectedSpace.mp C.joins
    let E:=fun i=>actualOriginalCorePairedFluxElectric (A:=A) S electric (C.point i).val (C.shift i) (C.phase i)
    obtain ⟨van,sp⟩:=F.actual_open_core_same_original_book_produces_developing_spin_at_every_point C.U C.op C.compact C.point C.a C.b C.c C.length C.positive C.closed C.inside C.cover E C.coef
      (fun i=>sy (C.point i).val) (fun i=>po (C.point i).val) C.Q C.Qunit W.τ W.τSmooth W.τPos W.ψ W.smooth W.price W.measurable C.density C.integrable C.vanishing C.A1 C.A1nonneg S C.watch C.A0 C.A0nonneg C.defect C.γ C.γpos C.anchored C.jet
    refine ⟨van x C.contains,?_⟩
    intro exactE
    apply sp u (fun i=>electric (C.point i).val) C.shift C.phase _ (fun _ _ _=>rfl) x C.contains
    intro i y hy
    apply exactE
    apply C.closed i
    exact ⟨actualSpaceCubeCL y,⟨⟨⟨hy.1.1.1.le,hy.1.1.2.le⟩,⟨hy.1.2.1.le,hy.1.2.2.le⟩⟩,⟨hy.2.1.le,hy.2.2.le⟩⟩,actualSpaceCubeCL.symm_apply_apply y⟩
  exact ⟨fun x=>(localBoth x).1,fun eq x=>(localBoth x).2 eq⟩

#print axioms actual_spin_one_sequence_and_its_original_measured_price_erase_the_true_fields_everywhere_and_produce_the_positive_improved_spin_after_electric_identification
end
end EMClassification.Tod3.SpinClifford