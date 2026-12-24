import integration_tod3.PairedFluxActualPartitionToStokes
import TOD4_GRAPH_ACTUAL_FILLING_WRITE_COMPACT_PHYSICAL_CORE

/-! A single actual compact-manifold cutoff on the original
current. The two normalized physical derivatives of its weighted
current agree on chart overlaps by the existing Piola machinery. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SwitchedFlux EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

def actualFillingCutoffCurrent {A : ActualSpatialMetricAtlas B}
    (W : ActualWrittenSwitchedField A)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (χ : B→ℝ) (C : ContMDiff CutModel 𝓘(ℝ) ∞ χ) :
    ActualWrittenSwitchedField A := by
  let k := fun p y=>χ ((A.chart p).symm y)
  have kC (p : B) : ContDiffOn ℝ ∞ (k p) (A.chart p).target :=
    actualFilling_written_scalar_smooth_on_same_chart (A.chart p) (he p) χ C
  have K (p q x : B) (hx : x∈(A.chart p).source∩(A.chart q).source) :
      k p (A.chart p x)=k q (A.transition p q (A.chart p x)) := by
    rw [A.transition_reads hx.1]
    change χ ((A.chart p).symm (A.chart p x))=χ ((A.chart q).symm (A.chart q x))
    rw [(A.chart p).left_inv hx.1,(A.chart q).left_inv hx.2]
  refine { W with
    E := fun p y=>k p y • W.E p y
    J := fun p y=>k p y • W.J p y
    smoothE := fun p i=>(kC p).mul (W.smoothE p i)
    smoothJ := fun p i=>(kC p).mul (W.smoothJ p i)
    ERead := ?_
    JRead := ?_ }
  · intro p q x h
    change k p (A.chart p x) • W.E p (A.chart p x)=
      ((actualSpatialJacobian (A.transition p q) (A.chart p x))⁻¹).mulVec
        (k q (A.transition p q (A.chart p x)) • W.E q (A.transition p q (A.chart p x)))
    rw [Matrix.mulVec_smul,←K p q x h,W.ERead p q x h]
    rfl
  · intro p q x h
    change k p (A.chart p x) • W.J p (A.chart p x)=
      ((actualSpatialJacobian (A.transition p q) (A.chart p x))⁻¹).mulVec
        (k q (A.transition p q (A.chart p x)) • W.J q (A.transition p q (A.chart p x)))
    rw [Matrix.mulVec_smul,←K p q x h,W.JRead p q x h]
    rfl

theorem actualFilling_actual_cutoff_current_intrinsic_read
    {A : ActualSpatialMetricAtlas B} (W : ActualWrittenSwitchedField A)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (χ : B→ℝ) (C : ContMDiff CutModel 𝓘(ℝ) ∞ χ) (x : B) :
    (actualFillingCutoffCurrent W he χ C).readIntrinsic x = W.physicalWeightedAt χ x := by
  let e := A.chart x
  let y := e x
  let k := χ ∘ e.symm
  have xs : x∈e.source := A.memSource x
  have yt : y∈e.target := e.map_source xs
  have c := ((actualFilling_written_scalar_smooth_on_same_chart e (he x) χ C).contDiffAt
    (e.open_target.mem_nhds yt)).differentiableAt (by simp)
  have dE (i : Ix3) := ((W.smoothE x i).contDiffAt (e.open_target.mem_nhds yt)).differentiableAt (by simp)
  have dJ (i : Ix3) := ((W.smoothJ x i).contDiffAt (e.open_target.mem_nhds yt)).differentiableAt (by simp)
  have r : k y=χ x := congrArg χ (e.left_inv xs)
  change actualNativeSwitchIntrinsicDensity (A.metric x) (W.left x) (W.right x)
    (fun z=>k z • W.E x z) (fun z=>k z • W.J x z) y=_
  rw [actual_native_switch_cutoff_product (A.metric x) (W.left x) (W.right x) k
    (W.E x) (W.J x) y c dE dJ,r]
  rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFillingCutoffCurrent
#print axioms EMClassification.Tod4.actualFilling_actual_cutoff_current_intrinsic_read