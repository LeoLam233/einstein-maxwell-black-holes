import integration_tod3.SpinActualOpenHalfMeasure
import integration_tod3.SpinActualMarkedPhysicalFibre
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Restrict to a genuine open part of the same physical manifold.
Its restricted atlas uses exactly the ambient metric coefficients
and the original chart transition germs. The spin transitions
therefore restrict without a new frame or a new spin bundle. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10300000

variable {M : Type*} [TopologicalSpace M]

namespace ActualSpatialMetricAtlas

def restrictOpenInclusion (U : Set M) (Uo : IsOpen U) [Nonempty U] :
    OpenPartialHomeomorph U M :=
  Uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U→M)

theorem restrictOpenInclusion_apply (U : Set M) (Uo : IsOpen U) [Nonempty U] (x : U) :
    restrictOpenInclusion U Uo x=x.val :=
  congrFun (Uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply (Subtype.val : U→M)) x

theorem restrictOpenInclusion_target (U : Set M) (Uo : IsOpen U) [Nonempty U] :
    (restrictOpenInclusion U Uo).target=U := by
  change (Uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U→M)).target=U
  rw [Uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_target]
  exact Subtype.range_coe

def restrictOpenChart (A : ActualSpatialMetricAtlas M) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (p : U) : OpenPartialHomeomorph U SpaceModel :=
  (restrictOpenInclusion U Uo).trans (A.chart p.val)

theorem restrictOpenChart_apply (A : ActualSpatialMetricAtlas M) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (p x : U) : A.restrictOpenChart U Uo p x=A.chart p.val x.val := by
  change A.chart p.val (restrictOpenInclusion U Uo x)=_
  rw [restrictOpenInclusion_apply]

theorem restrictOpenChart_source (A : ActualSpatialMetricAtlas M) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (p : U) : (A.restrictOpenChart U Uo p).source=Subtype.val ⁻¹' (A.chart p.val).source := by
  rw [restrictOpenChart,OpenPartialHomeomorph.trans_source]
  change (Uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U→M)).source ∩
    (restrictOpenInclusion U Uo) ⁻¹' (A.chart p.val).source=_
  rw [Uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source,univ_inter]
  ext x
  change restrictOpenInclusion U Uo x∈(A.chart p.val).source↔x.val∈(A.chart p.val).source
  rw [restrictOpenInclusion_apply]

theorem restrictOpenChart_target (A : ActualSpatialMetricAtlas M) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (p : U) : (A.restrictOpenChart U Uo p).target=A.halfWrittenTarget U p.val := by
  rw [restrictOpenChart,OpenPartialHomeomorph.trans_target,restrictOpenInclusion_target]
  rfl

theorem restrictOpenChart_inv_apply (A : ActualSpatialMetricAtlas M) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (p : U) (y : SpaceModel) (hy : y∈(A.restrictOpenChart U Uo p).target) :
    ((A.restrictOpenChart U Uo p).symm y).val=(A.chart p.val).symm y := by
  let e := A.chart p.val
  let I := restrictOpenInclusion U Uo
  have h : e.symm y∈I.target := by
    rw [restrictOpenInclusion_target]
    rw [A.restrictOpenChart_target U Uo p] at hy
    exact hy.2
  change (I.symm (e.symm y)).val=e.symm y
  rw [←restrictOpenInclusion_apply U Uo (I.symm (e.symm y)),I.right_inv h]

theorem restrictOpen_transition_germ (A : ActualSpatialMetricAtlas M) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (p q : U) (y : SpaceModel) (hy : y∈(A.restrictOpenChart U Uo p).target) :
    (fun z=>A.restrictOpenChart U Uo q ((A.restrictOpenChart U Uo p).symm z))=ᶠ[𝓝 y]
      A.transition p.val q.val := by
  filter_upwards [(A.restrictOpenChart U Uo p).open_target.eventually_mem hy] with z hz
  rw [A.restrictOpenChart_apply U Uo q,A.restrictOpenChart_inv_apply U Uo p z hz]
  rfl

def restrictOpen (A : ActualSpatialMetricAtlas M) (U : Set M) (Uo : IsOpen U) [Nonempty U] :
    ActualSpatialMetricAtlas U where
  chart := A.restrictOpenChart U Uo
  memSource := by
    intro p
    rw [A.restrictOpenChart_source U Uo p]
    exact A.memSource p.val
  metric := fun p=>A.metric p.val
  metricPositive := by
    intro p y hy
    rw [A.restrictOpenChart_target U Uo p] at hy
    exact A.metricPositive p.val y hy.1
  metricSmooth := by
    intro p a b
    rw [A.restrictOpenChart_target U Uo p]
    exact (A.metricSmooth p.val a b).mono inter_subset_left
  transitionDiff := by
    intro p q x hx
    have py := (A.restrictOpenChart U Uo p).map_source hx.1
    have C := A.restrictOpen_transition_germ U Uo p q _ py
    rw [A.restrictOpenChart_apply U Uo p] at C
    have hp := hx.1
    have hq := hx.2
    rw [A.restrictOpenChart_source U Uo p] at hp
    rw [A.restrictOpenChart_source U Uo q] at hq
    rw [A.restrictOpenChart_apply U Uo p]
    exact (A.transitionDiff p.val q.val x.val ⟨hp,hq⟩).congr_of_eventuallyEq C
  metricTransition := by
    intro p q x hx
    have py := (A.restrictOpenChart U Uo p).map_source hx.1
    have C := A.restrictOpen_transition_germ U Uo p q _ py
    have hp := hx.1
    have hq := hx.2
    rw [A.restrictOpenChart_source U Uo p] at hp
    rw [A.restrictOpenChart_source U Uo q] at hq
    unfold actualNativeSpatialMetricPull
    rw [C.fderiv_eq]
    have Cz := C.eq_of_nhds
    change A.restrictOpenChart U Uo q ((A.restrictOpenChart U Uo p).symm (A.restrictOpenChart U Uo p x))=
      A.transition p.val q.val (A.restrictOpenChart U Uo p x) at Cz
    change _=_*A.metric q.val (A.restrictOpenChart U Uo q
      ((A.restrictOpenChart U Uo p).symm (A.restrictOpenChart U Uo p x)))*_
    rw [Cz,A.restrictOpenChart_apply U Uo p]
    exact A.metricTransition p.val q.val x.val ⟨hp,hq⟩

theorem restrictOpenChart_mem_ambient (A : ActualSpatialMetricAtlas M)
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (p x : U)
    (hx : x∈(A.restrictOpenChart U Uo p).source) :
    x.val∈(A.chart p.val).source := by
  rw [A.restrictOpenChart_source U Uo p] at hx
  exact hx

end ActualSpatialMetricAtlas

variable {A : ActualSpatialMetricAtlas M}

def ActualC30RMarkedSpinLift.restrictOpenPhysical (F : ActualC30RMarkedSpinLift A)
    (U : Set M) (Uo : IsOpen U) [Nonempty U] :
    ActualC30RMarkedSpinLift (A.restrictOpen U Uo) where
  coframe := fun p=>F.coframe p.val
  coframeMetric := by
    intro p y hy
    change y∈(A.restrictOpenChart U Uo p).target at hy
    rw [A.restrictOpenChart_target U Uo p] at hy
    exact F.coframeMetric p.val y hy.1
  coframeSmooth := by
    intro p i j
    change ContDiffOn ℝ ∞ (fun y=>F.coframe p.val y i j) (A.restrictOpenChart U Uo p).target
    rw [A.restrictOpenChart_target U Uo p]
    exact (F.coframeSmooth p.val i j).mono inter_subset_left
  lift := fun p q x=>F.lift p.val q.val x.val
  unit := fun p q x hp hq=>F.unit p.val q.val x.val
    (A.restrictOpenChart_mem_ambient U Uo p x hp) (A.restrictOpenChart_mem_ambient U Uo q x hq)
  identity := fun p x hp=>F.identity p.val x.val (A.restrictOpenChart_mem_ambient U Uo p x hp)
  reverse := fun p q x hp hq=>F.reverse p.val q.val x.val
    (A.restrictOpenChart_mem_ambient U Uo p x hp) (A.restrictOpenChart_mem_ambient U Uo q x hq)
  cocycle := fun p q r x hp hq hr=>F.cocycle p.val q.val r.val x.val
    (A.restrictOpenChart_mem_ambient U Uo p x hp) (A.restrictOpenChart_mem_ambient U Uo q x hq)
    (A.restrictOpenChart_mem_ambient U Uo r x hr)
  physical := by
    intro p q x hp hq
    let e := A.restrictOpenChart U Uo p
    let e' := A.restrictOpenChart U Uo q
    have C := A.restrictOpen_transition_germ U Uo p q (e x) (e.map_source hp)
    change F.coframe q.val (e' x)*actualSpatialTransferMatrix
        (fderiv ℝ (fun z=>e' (e.symm z)) (e x))=nativeSpinQMatrix (F.lift p.val q.val x.val)*F.coframe p.val (e x)
    rw [C.fderiv_eq]
    change F.coframe q.val (A.restrictOpenChart U Uo q x)*actualSpatialTransferMatrix
        (fderiv ℝ (A.transition p.val q.val) (A.restrictOpenChart U Uo p x))=_
    rw [A.restrictOpenChart_apply U Uo q,A.restrictOpenChart_apply U Uo p]
    exact F.physical p.val q.val x.val (A.restrictOpenChart_mem_ambient U Uo p x hp)
      (A.restrictOpenChart_mem_ambient U Uo q x hq)
  smoothScalar := by
    intro p q
    let e := A.restrictOpenChart U Uo p
    let e' := A.restrictOpenChart U Uo q
    change ContDiffOn ℝ ∞ (fun y=>(F.lift p.val q.val (e.symm y).val).1)
      (e.target∩e.symm ⁻¹' e'.source)
    have sub : e.target∩e.symm ⁻¹' e'.source⊆
        (A.chart p.val).target∩(A.chart p.val).symm ⁻¹' (A.chart q.val).source := by
      intro y hy
      have ht := hy.1
      rw [show e.target=A.halfWrittenTarget U p.val from A.restrictOpenChart_target U Uo p] at ht
      refine ⟨ht.1,?_⟩
      change (A.chart p.val).symm y∈(A.chart q.val).source
      rw [←A.restrictOpenChart_inv_apply U Uo p y hy.1]
      exact A.restrictOpenChart_mem_ambient U Uo q (e.symm y) hy.2
    exact (F.smoothScalar p.val q.val).mono sub |>.congr (fun y hy=>by rw [A.restrictOpenChart_inv_apply U Uo p y hy.1])
  smoothVector := by
    intro p q i
    let e := A.restrictOpenChart U Uo p
    let e' := A.restrictOpenChart U Uo q
    change ContDiffOn ℝ ∞ (fun y=>(F.lift p.val q.val (e.symm y).val).2 i)
      (e.target∩e.symm ⁻¹' e'.source)
    have sub : e.target∩e.symm ⁻¹' e'.source⊆
        (A.chart p.val).target∩(A.chart p.val).symm ⁻¹' (A.chart q.val).source := by
      intro y hy
      have ht := hy.1
      rw [show e.target=A.halfWrittenTarget U p.val from A.restrictOpenChart_target U Uo p] at ht
      refine ⟨ht.1,?_⟩
      change (A.chart p.val).symm y∈(A.chart q.val).source
      rw [←A.restrictOpenChart_inv_apply U Uo p y hy.1]
      exact A.restrictOpenChart_mem_ambient U Uo q (e.symm y) hy.2
    exact (F.smoothVector p.val q.val i).mono sub |>.congr (fun y hy=>by rw [A.restrictOpenChart_inv_apply U Uo p y hy.1])

#print axioms ActualSpatialMetricAtlas.restrictOpen
#print axioms ActualC30RMarkedSpinLift.restrictOpenPhysical
end
end EMClassification.Tod3.SpinClifford