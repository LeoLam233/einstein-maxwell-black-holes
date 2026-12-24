import integration_tod3.PairedFluxActualIntrinsicAtlas
import integration_tod3.PairedFluxActualCompactCollarLedger

/-! No new directed cutoff current appears when the actual physical
collar partition is summed. The derivative correction is canceled
on the same physical field, pointwise in a real written chart. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
 
def ActualWrittenSwitchedField.readIntrinsic {A : ActualSpatialMetricAtlas M}
    (W : ActualWrittenSwitchedField A) (x : M) : ℝ :=
  actualNativeSwitchIntrinsicDensity (A.metric x) (W.left x) (W.right x) (W.E x) (W.J x) (A.chart x x)

def ActualWrittenSwitchedField.physicalWeightedAt {A : ActualSpatialMetricAtlas M}
    (W : ActualWrittenSwitchedField A) (χ : M→ℝ) (x : M) : ℝ :=
  χ x*W.readIntrinsic x+
    dot (fun i=>normCutSpatialPartial (χ ∘ (A.chart x).symm) (A.chart x x) i)
      (actualNativeSwitchVector (W.left x) (W.right x) (W.E x) (W.J x) (A.chart x x))

omit [MeasurableSpace M] [BorelSpace M] in
theorem actual_native_physically_partitioned_switch_cancels {I : Type*}
    {A : ActualSpatialMetricAtlas M} (W : ActualWrittenSwitchedField A)
    (P : Finset I) (χ : I→M→ℝ) (x : M)
    (cd : ∀ k∈P,DifferentiableAt ℝ (χ k ∘ (A.chart x).symm) (A.chart x x))
    (part : (fun y=>∑ k∈P,χ k y)=ᶠ[𝓝 x] (fun _=>(1:ℝ))) :
    (∑ k∈P,W.physicalWeightedAt (χ k) x)=W.readIntrinsic x := by
  let e := A.chart x
  let z := e x
  let c := fun k=>χ k ∘ e.symm
  let S := W.readIntrinsic x
  have xs : x∈e.source := A.memSource x
  have ht : z∈e.target := e.map_source xs
  have D : ContinuousAt e.symm z :=
    e.symm.continuousOn.continuousAt (e.open_target.mem_nhds ht)
  have D' : Tendsto e.symm (𝓝 z) (𝓝 x) := by
    change Tendsto e.symm (𝓝 z) (𝓝 (e.symm z)) at D
    rwa [show e.symm z=x from e.left_inv xs] at D
  have eP : (fun y=>∑ k∈P,c k y)=ᶠ[𝓝 z] (fun _=>(1:ℝ)) := part.comp_tendsto D'
  have ep (i : Ix3) := ((W.smoothE x i z ht).contDiffAt (e.open_target.mem_nhds ht)).differentiableAt (by simp)
  have jp (i : Ix3) := ((W.smoothJ x i z ht).contDiffAt (e.open_target.mem_nhds ht)).differentiableAt (by simp)
  have Z := actual_native_switch_partition_cancellation P (A.metric x)
    (W.left x) (W.right x) (W.E x) (W.J x) c z cd ep jp eP
  have EQ (k : I) (hk : k∈P) :
      actualNativeSwitchIntrinsicDensity (A.metric x) (W.left x) (W.right x)
        (fun y=>c k y • W.E x y) (fun y=>c k y • W.J x y) z=
      W.physicalWeightedAt (χ k) x := by
    rw [actual_native_switch_cutoff_product (A.metric x) (W.left x) (W.right x)
      (c k) (W.E x) (W.J x) z (cd k hk) ep jp]
    have c0 : c k z=χ k x := by change χ k (e.symm (e x))=χ k x; rw [e.left_inv xs]
    rw [c0]
    rfl
  rw [←Finset.sum_congr rfl EQ]
  exact Z

theorem actual_native_finite_stokes_consumes_physical_partition {I : Type*}
    [Nonempty M] [SecondCountableTopology M]
    (A : ActualSpatialMetricAtlas M) (W : ActualWrittenSwitchedField A)
    (P : Finset I) (χ : I→M→ℝ) (K : Set M) (Km : MeasurableSet K)
    (C : I→ActualNativeSwitchedCollar A)
    (sub : ∀ i∈P,(C i).U⊆K) (wm : ∀ i∈P,Measurable (W.physicalWeightedAt (χ i)))
    (int : ∀ i∈P,IntegrableOn (W.physicalWeightedAt (χ i)) K A.volume)
    (read : ∀ i∈P,∀ x∈(C i).U,
      W.physicalWeightedAt (χ i) x=(C i).chartIntegrand (A.chart (C i).p x))
    (off : ∀ i∈P,∀ x∈K,x∉(C i).U→W.physicalWeightedAt (χ i) x=0)
    (cd : ∀ x∈K,∀ i∈P,DifferentiableAt ℝ (χ i ∘ (A.chart x).symm) (A.chart x x))
    (part : ∀ x∈K,(fun y=>∑ i∈P,χ i y)=ᶠ[𝓝 x](fun _=>(1:ℝ))) :
    (∫ x in K,W.readIntrinsic x ∂A.volume)=∑ i∈P,((C i).face (C i).far-(C i).face (C i).near) :=
  actual_native_Stokes_compact_physical_collar_sum P A K Km C W.readIntrinsic
    (fun i=>W.physicalWeightedAt (χ i)) sub wm int read off
    (fun x hx=>actual_native_physically_partitioned_switch_cancels W P χ x (cd x hx) (part x hx))

#print axioms actual_native_physically_partitioned_switch_cancels
#print axioms actual_native_finite_stokes_consumes_physical_partition
end
end EMClassification.Tod3.SwitchedFlux
