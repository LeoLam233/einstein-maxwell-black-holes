import CAUSAL
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

open Set Filter
open scoped Manifold ContDiff Topology
namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ∞ M] [T2Space M]

noncomputable def actualCausalAuxBump (p : M)
    (b : ContDiffBump (extChartAt STModel p p)) (x : M) :
    ℝ × SpaceTimeModel := by
  classical
  let e := extChartAt STModel p
  exact if x ∈ e.source then (b (e x), b (e x) • e x) else 0

/-- A genuine smooth compactly-supported coordinate patch. The support
does not leak across the boundary of the actual chart. -/
theorem actualCausalAuxBump_smooth (p : M)
    (b : ContDiffBump (extChartAt STModel p p))
    (hb : Metric.closedBall (extChartAt STModel p p) b.rOut ⊆
      (extChartAt STModel p).target) :
    ContMDiff STModel 𝓘(ℝ,ℝ × SpaceTimeModel) ∞ (actualCausalAuxBump p b) := by
  classical
  let e := extChartAt STModel p
  let B := Metric.closedBall (e p) b.rOut
  let K := e.symm '' B
  let Φ : SpaceTimeModel → ℝ × SpaceTimeModel := fun y => (b y,b y • y)
  have hΦ : ContDiff ℝ ∞ Φ := b.contDiff.prodMk (b.contDiff.smul contDiff_id)
  have hK : IsClosed K :=
    ((isCompact_closedBall (e p) b.rOut).image_of_continuousOn
      ((continuousOn_extChartAt_symm p).mono hb)).isClosed
  have hKs : K ⊆ e.source := by
    rintro _ ⟨y,hy,rfl⟩
    exact e.map_target (hb hy)
  have hzero (y : M) (hy : y ∉ K) : actualCausalAuxBump p b y = 0 := by
    by_cases hys : y ∈ e.source
    · have hyB : e y ∉ B := by
        intro he
        exact hy ⟨e y,he,e.left_inv hys⟩
      have hdist : b.rOut ≤ dist (e y) (e p) := by
        have hlt : b.rOut < dist (e y) (e p) :=
          lt_of_not_ge (fun hh => hyB (Metric.mem_closedBall.mpr hh))
        exact hlt.le
      have hbzero := b.zero_of_le_dist hdist
      change (if y ∈ e.source then (b (e y),b (e y) • e y) else 0) = 0
      calc
        (if y ∈ e.source then (b (e y),b (e y) • e y) else 0) =
            (0,0) := by rw [ite_eq_left hys,hbzero,zero_smul]
        _ = 0 := rfl
    · simp only [actualCausalAuxBump,e,ite_eq_right hys]
  intro x
  by_cases hx : x ∈ e.source
  · have hN : (chartAt SpaceTimeModel p).source ∈ 𝓝 x := by
      simpa only [e,extChartAt_source] using (isOpen_extChartAt_source p).mem_nhds hx
    have heOn : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) ∞ e
        (chartAt SpaceTimeModel p).source := contMDiffOn_extChartAt
    have he : ContMDiffAt STModel 𝓘(ℝ,SpaceTimeModel) ∞ e x :=
      heOn.contMDiffAt hN
    have hloc : ContMDiffAt STModel 𝓘(ℝ,ℝ × SpaceTimeModel) ∞ (Φ ∘ e) x :=
      (contMDiff_iff_contDiff.mpr hΦ).contMDiffAt.comp x he
    apply hloc.congr_of_eventuallyEq
    filter_upwards [(isOpen_extChartAt_source p).mem_nhds hx] with y hy
    simp only [actualCausalAuxBump,e,ite_eq_left hy,Function.comp_apply,Φ]
  · have hxK : x ∉ K := fun h => hx (hKs h)
    have hconst : ContMDiffAt STModel 𝓘(ℝ,ℝ × SpaceTimeModel) ∞
        (fun _ : M => (0 : ℝ × SpaceTimeModel)) x := contMDiffAt_const
    apply hconst.congr_of_eventuallyEq
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
    exact hzero y hy

omit [IsManifold STModel ∞ M] [T2Space M] in
theorem actualCausalAuxBump_eq_pair_on_core (p : M)
    (b : ContDiffBump (extChartAt STModel p p)) {x : M}
    (hx : x ∈ (extChartAt STModel p).source)
    (hcore : extChartAt STModel p x ∈ Metric.closedBall (extChartAt STModel p p) b.rIn) :
    actualCausalAuxBump p b x = (1,extChartAt STModel p x) := by
  have hb := b.one_of_mem_closedBall hcore
  simp only [actualCausalAuxBump,ite_eq_left hx,hb,one_smul]


variable {I : Type*}

omit [IsManifold STModel ∞ M] [T2Space M] in
/-- A finite family of the actual bump coordinates separates all points
of the compact diamond covered by its cores. -/
theorem actualCausalAuxFamily_injOn
    (p : I → M) (b : ∀ i, ContDiffBump (extChartAt STModel (p i) (p i)))
    (K : Set M)
    (hcover : ∀ x ∈ K, ∃ i, x ∈ (extChartAt STModel (p i)).source ∧
      extChartAt STModel (p i) x ∈ Metric.closedBall (extChartAt STModel (p i) (p i)) (b i).rIn) :
    InjOn (fun x i => actualCausalAuxBump (p i) (b i) x) K := by
  classical
  intro x hx y _ heq
  obtain ⟨i,hxs,hxc⟩ := hcover x hx
  let e := extChartAt STModel (p i)
  have hEq := congrFun heq i
  have hxP : actualCausalAuxBump (p i) (b i) x = (1,e x) :=
    actualCausalAuxBump_eq_pair_on_core (p i) (b i) hxs hxc
  have hyP : actualCausalAuxBump (p i) (b i) y = (1,e x) := hEq.symm.trans hxP
  have hys : y ∈ e.source := by
    by_contra! hns
    have hy0 : actualCausalAuxBump (p i) (b i) y = 0 := by
      simp only [actualCausalAuxBump,e,ite_eq_right hns]
    have hb := congrArg Prod.fst (hyP.symm.trans hy0)
    exact one_ne_zero hb
  have hval : ((b i) (e y),(b i) (e y) • e y) = (1,e x) := by
    simpa only [actualCausalAuxBump,e,ite_eq_left hys] using hyP
  have hcoef : (b i) (e y) = 1 := congrArg Prod.fst hval
  have hxy : e y = e x := by
    have h := congrArg Prod.snd hval
    change (b i) (e y) • e y = e x at h
    simpa only [hcoef,one_smul] using h
  exact (e.injOn hys hxs hxy).symm

end EMClassification

#print axioms EMClassification.actualCausalAuxBump_smooth
#print axioms EMClassification.actualCausalAuxBump_eq_pair_on_core
#print axioms EMClassification.actualCausalAuxFamily_injOn
