import TOD4_MAXIMAL_GRAPH_SYMBOL_R8
import GEODESIC_ACTUAL_CHART_CONE_R2
import DOC_ACTUAL_FLOWBOX_SMOOTH_PRODUCT
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod4
/-- Subspace inclusion is the physical map here. Its positive future conormal
differentiates to zero on its own three tangent columns. At a nonzero such
vector strict negativity is excluded in either orientation; the remaining
observer-orthogonal case is spacelike by Lorentz signature. T is not used. -/
theorem ClassificationInput.the_actual_positive_causal_coorientation_of_the_same_section_gives_its_true_spatial_writer_strict_positive_physical_gram_at_every_interior_point
    (H:ClassificationInput (M:=M) (S:=S)) (G:Set H.outside)(c:OpenPartialHomeomorph G SpaceModel)
    (y:SpaceModel)(yc:y∈c.target)(j:SpaceModel→M)(m:M)(d:M→ℝ)
    (written:∀ᶠ x in 𝓝 y,(c.symm x).val.val=j x)
    (es:j y∈(extChartAt STModel m).source)(js:ContMDiffAt CutModel STModel ∞ j y)
    (rank:Injective (fderiv ℝ ((extChartAt STModel m)∘j) y))
    (ds:MDifferentiableAt STModel RModel d (j y))
    (side:∀v:TVec (j y),FutureCausal H.g H.timeDirection (j y) v→(0:ℝ)<mfderiv STModel RModel d (j y) v)
    (germ:∀ᶠ u in 𝓝 (c.symm y).val,u∈G↔d u.val=0):
    let L:=mfderiv CutModel STModel j y
    let D:=mfderiv STModel RModel d (j y)
    Injective L ∧ (∀v:SpaceModel,D (L v)=0)∧ (0:ℝ)<D (H.timeDirection (j y)) ∧
      ∀v:SpaceModel,v≠0→0<H.g (j y) (L v) (L v):=by
  classical
  intro L D
  let e:=extChartAt STModel m
  have cs:ContMDiffAt STModel STModel ∞ e (j y):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using es)
  have J:=mfderiv_comp y (cs.mdifferentiableAt (by simp)) (js.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at J
  have inj:Injective L:=by
    intro u v eq
    apply rank
    rw [J]
    exact congrArg (mfderiv STModel STModel e (j y)) eq
  have cn:ContinuousAt (fun x:SpaceModel=>(c.symm x).val) y:=
    continuous_subtype_val.continuousAt.comp (c.symm.continuousOn.continuousAt (c.open_target.mem_nhds yc))
  have zero:d∘j=ᶠ[𝓝 y] fun _=>0:=by
    filter_upwards [written,cn.tendsto.eventually germ] with x wx gx
    change d (j x)=0
    rw [←wx];exact gx.mp (c.symm x).property
  have chain:=mfderiv_comp y ds (js.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at chain
  have c0:HasFDerivAt (fun _:SpaceModel=>(0:ℝ)) (0:SpaceModel→L[ℝ]ℝ) y:=hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) y
  have dz:fderiv ℝ (d∘j) y=(0:SpaceModel→L[ℝ]ℝ):=zero.fderiv_eq.trans c0.fderiv
  have tang(v:SpaceModel):D (L v)=0:=by
    have c:=congrArg (fun a:SpaceModel→L[ℝ]ℝ=>a v) chain.symm
    exact c.trans (congrArg (fun a:SpaceModel→L[ℝ]ℝ=>a v) dz)
  let n:=H.timeDirection (j y)
  have n0:H.g (j y) n n<0:=H.timelike_direction _
  have dn:(0:ℝ)<D n:=side n ⟨n0.le,n0⟩
  refine ⟨inj,tang,dn,?_⟩
  intro v hv
  have nv:L v≠0:=fun eq=>hv (inj (eq.trans (map_zero L).symm))
  by_contra! bad
  rcases lt_trichotomy (H.g (j y) (L v) n) 0 with f|o|r
  · exact (ne_of_gt (side (L v) ⟨bad,f⟩)) (tang v)
  · exact (not_lt_of_ge bad) (actualTimelikeOrthogonalPositive H.g H.lorentz (j y) n (L v) n0 o nv)
  · have F:FutureCausal H.g H.timeDirection (j y) (-(L v)):=by
      constructor
      · simpa only [map_neg, _root_.neg_apply,neg_neg] using bad
      · simpa only [map_neg, _root_.neg_apply,neg_lt_zero] using r
    have dn':(0:ℝ)<D (-(L v)):=side _ F
    rw [map_neg,tang,neg_zero] at dn'
    exact (lt_irrefl _) dn'
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_actual_positive_causal_coorientation_of_the_same_section_gives_its_true_spatial_writer_strict_positive_physical_gram_at_every_interior_point
