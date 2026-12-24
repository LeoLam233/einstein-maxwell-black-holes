import integration_tod3.SpinActualMarkedHilbertLocalL2
import integration_tod3.SpinActualLocalL2Quaternion
import integration_tod3.SpinActualMarkedAnnSmoothNull
import integration_tod3.SpinActualMarkedWeightedDiracRange

/-! The original weighted Hilbert orthogonal complement has a
same-a.e. smooth solution of the actual marked Dirac in every
native chart neighborhood. All local hypotheses are produced
from the same physical Hilbert vector, metric and orientation. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 PairedGeometry SpinWeak
open scoped Topology ContDiff BigOperators Matrix NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [LocallyCompactSpace M] [Nonempty M]
  {A : ActualSpatialMetricAtlas M}

namespace ActualSpinBorelPartition

theorem actual_weighted_Dirac_range_annihilator_locally_smooth_and_null
    (B : ActualSpinBorelPartition A) (F : ActualC30RMarkedSpinLift A)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (weight : M→ℝ≥0) (wc : Continuous weight) (wp : ∀ x,0<weight x)
    (g : SpinWeightedL2 ActualSpinHilbert A.volume (fun x=>(weight x)⁻¹))
    (ann : g∈(B.actualWeightedDiracRange F smooth weight wc wp)ᗮ)
    (mark : M→SpaceModel→ℝ)
    (mark1 : ∀ p y,y∈(A.chart p).target→mark p y*mark p y=1)
    (markLocal : ∀ p y,y∈(A.chart p).target→mark p=ᶠ[𝓝 y](fun _=>mark p y))
    (frame : ∀ p y,y∈(A.chart p).target→
      F.coframe p y=actualPhysicalOrientedSpinCoframe (mark p y) (A.metric p y))
    (sym : ∀ p y,y∈(A.chart p).target→∀ a b,A.metric p y a b=A.metric p y b a)
    (pos : ∀ p y,y∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (p : M) {x : SpaceModel} (hx : x∈(A.chart p).target) :
    ∃ (V : Set SpaceModel) (q : SpaceModel→Spin),IsOpen V ∧ x∈V ∧ V⊆(A.chart p).target ∧
      (∀ a,ContDiffOn ℝ ∞ (fun y=>q y a) V) ∧
      q=ᵐ[(MeasureTheory.volume : Measure SpaceModel).restrict V]
        F.writtenSection (B.writeHilbert F (spinWeightedDualRead A.volume weight g)) p ∧
      ∀ y∈V,F.chartDirac p q y=0 := by
  let v := spinWeightedDualRead A.volume weight g
  let u := F.writtenSection (B.writeHilbert F v) p
  let σ := mark p x
  have vm : Measurable v := by
    unfold v spinWeightedDualRead
    exact (wc.measurable.coe_nnreal_real.inv).smul (Lp.stronglyMeasurable g).measurable
  have vL := actual_spinWeightedDualRead_memLp A.volume weight wc.measurable wp g
  obtain ⟨r,r0,Bsub,L₂⟩ :=
    B.actual_writeHilbert_native_ordinaryLocalL2_near F v vm weight wc wp vL p hx
  have near : ∀ᶠ y in 𝓝 x,y∈Metric.ball x r ∧ mark p y=σ := by
    filter_upwards [Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self r0),markLocal p x hx] with y hy hσ
    exact ⟨hy,hσ⟩
  obtain ⟨s,s0,h⟩ := Metric.mem_nhds_iff.mp near
  let U := Metric.ball x s
  have Usub : U⊆(A.chart p).target := fun y hy=>Bsub (h hy).1
  have UL : ActualNativeSpinLocalL2 U u :=
    actual_native_spin_LocalL2_restrict (fun _ hy=>(h hy).1) L₂
  have Um : EqOn (F.coframe p) (fun y=>actualPhysicalOrientedSpinCoframe σ (A.metric p y)) U := by
    intro y hy
    rw [frame p y (Usub hy),(h hy).2]
  have Sq : σ*σ=1 := mark1 p x hx
  have sg : σ=1 ∨ σ= -1 := by
    have E : (σ-1)*(σ+1)=0 := by nlinarith only [Sq]
    rcases mul_eq_zero.mp E with l|r
    · exact Or.inl (by linarith only [l])
    · exact Or.inr (by linarith only [r])
  have weak := B.actual_global_Dirac_annihilator_reads_native_distribution F smooth v vm
    (B.actualWeightedDiracRange_orthogonal_reads_ordinary_true_tests F smooth weight wc wp g ann) p
  obtain ⟨V,q,VO,xV,VU,C,E,N⟩ := F.actual_marked_weak_has_same_smooth_physical_null_representative
    p Metric.isOpen_ball Usub (Metric.mem_ball_self s0) σ sg (sym p) (pos p) Um u
    (actual_native_spin_localL2_quaternion_action UL (nativeSpinQConj (actualSpinSignQuaternion σ))) weak
  exact ⟨V,q,VO,xV,VU.trans Usub,C,E,N⟩

#print axioms actual_weighted_Dirac_range_annihilator_locally_smooth_and_null
end ActualSpinBorelPartition
end
end EMClassification.Tod3.SpinClifford