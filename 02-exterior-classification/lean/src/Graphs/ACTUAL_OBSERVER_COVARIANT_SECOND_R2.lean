import TOD4_GRAPH_ACTUAL_OBSERVER_COVARIANT_FIRST
import TOD4_HORIZONTAL_ACTUAL_GAUSS_MOVING_CURVATURE_R7

/-! The pulled second derivative of the real observer differs
from its ambient tensor only by the genuine second fundamental
vector of this same immersion. The correction traces to zero
on the maximal graph before any weighted estimate. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff BigOperators
noncomputable section

def actualGraphAmbientObserverSecond
    (G : Cov2) (V : SpaceTimeModel→SpaceTimeModel) (p a b : SpaceTimeModel) : SpaceTimeModel :=
  fderiv ℝ (fderiv ℝ V) p a b+
    fderiv ℝ (chartGamma G) p a b (V p)+
    chartGamma G p b (fderiv ℝ V p a)+
    chartGamma G p a (fderiv ℝ V p b)+
    chartGamma G p a (chartGamma G p b (V p))-
    normChartNabla G V p (chartGamma G p a b)

theorem actualGraph_observer_composite_second_jet
    (j : SpaceModel→SpaceTimeModel) (V : SpaceTimeModel→SpaceTimeModel)
    (x u v : SpaceModel) (hj : ContDiffAt ℝ (1+1) j x)
    (hV : ContDiffAt ℝ (1+1) V (j x))
    (hn : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ j y ∧ DifferentiableAt ℝ V (j y)) :
    fderiv ℝ (fderiv ℝ (V∘j)) x u v=
      fderiv ℝ (fderiv ℝ V) (j x) (fderiv ℝ j x u) (fderiv ℝ j x v)+
      fderiv ℝ V (j x) (fderiv ℝ (fderiv ℝ j) x u v) := by
  let J := fderiv ℝ j
  let L := fderiv ℝ V
  have hdJ : DifferentiableAt ℝ J x := ((hj.fderiv_right (m:=1) (by simp)).differentiableAt (by decide))
  have hdL : DifferentiableAt ℝ L (j x) := ((hV.fderiv_right (m:=1) (by simp)).differentiableAt (by decide))
  have hdV : DifferentiableAt ℝ (L∘j) x := hdL.comp x (hj.differentiableAt (by decide))
  have hBare := (hdV.hasFDerivAt.clm_apply
    (hdJ.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜:=ℝ) v x))).fderiv
  have h := congrArg (fun Q : SpaceModel→L[ℝ]SpaceTimeModel=>Q u) hBare
  simp only [add_apply,ContinuousLinearMap.comp_apply,zero_apply,map_zero,zero_add] at h
  have dComp : fderiv ℝ (L∘j) x=(fderiv ℝ L (j x)).comp (J x) :=
    (hdL.hasFDerivAt.comp x (hj.differentiableAt (by decide)).hasFDerivAt).fderiv
  have E : (fun y=>fderiv ℝ (V∘j) y v)=ᶠ[𝓝 x] fun y=>L (j y) (J y v) := by
    filter_upwards [hn] with y hy
    have z := (hy.2.hasFDerivAt.comp y hy.1.hasFDerivAt).fderiv
    exact congrArg (fun Q : SpaceModel→L[ℝ]SpaceTimeModel=>Q v) z
  have hQ := (((hV.comp x hj).fderiv_right (m:=1) (by simp)).differentiableAt (by decide)).hasFDerivAt
  have fRead : fderiv ℝ (fun y=>fderiv ℝ (V∘j) y v) x u=fderiv ℝ (fderiv ℝ (V∘j)) x u v := by
    have b := (hQ.clm_apply (hasFDerivAt_const (𝕜:=ℝ) v x)).fderiv
    rw [b]
    simp only [add_apply,ContinuousLinearMap.comp_apply,zero_apply,map_zero,zero_add]
    rfl
  rw [←fRead,E.fderiv_eq]
  change fderiv ℝ (fun y=>(L∘j) y (J y v)) x u=_
  rw [h]
  change L (j x) (fderiv ℝ J x u v)+fderiv ℝ (L∘j) x u (J x v)=_
  rw [dComp,ContinuousLinearMap.comp_apply,add_comm]

theorem actualGraph_observer_pull_second_same_ambient
    (G : Cov2) (j : SpaceModel→SpaceTimeModel) (V : SpaceTimeModel→SpaceTimeModel)
    (x u v : SpaceModel) (M : MetricConnectionAt G (j x))
    (hj : ContDiffAt ℝ (1+1) j x) (hV : ContDiffAt ℝ (1+1) V (j x))
    (hNear : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ j y ∧ DifferentiableAt ℝ V (j y)) :
    normCutPullNabla G j (fun y=>normCutPullNabla G j (V∘j) y v) x u=
      actualGraphAmbientObserverSecond G V (j x) (fderiv ℝ j x u) (fderiv ℝ j x v)+
      normChartNabla G V (j x) (immersionSecond G j x u v) := by
  let a := fderiv ℝ j x u
  let b := fderiv ℝ j x v
  let c := fderiv ℝ (fderiv ℝ j) x u v
  let p := j x
  have h₁ : fderiv ℝ (V∘j) x=(fderiv ℝ V p).comp (fderiv ℝ j x) :=
    ((hV.differentiableAt (by decide)).hasFDerivAt.comp x (hj.differentiableAt (by decide)).hasFDerivAt).fderiv
  have h₂ := norm_cut_exact_pulled_nabla_derivative G j (V∘j) x u v M hj (hV.comp x hj)
  change fderiv ℝ (fun y=>normCutPullNabla G j (V∘j) y v) x u+
    chartGamma G p a (normCutPullNabla G j (V∘j) x v)=_
  rw [h₂,actualGraph_observer_composite_second_jet j V x u v hj hV hNear,h₁]
  rw [actualGraph_observer_pull_first_same_ambient G j V x v
    (hj.differentiableAt (by decide)) (hV.differentiableAt (by decide))]
  unfold actualGraphAmbientObserverSecond normChartNabla
  rw [immersionSecond_apply]
  simp only [Function.comp_apply,ContinuousLinearMap.comp_apply,map_add,add_apply,a,p]
  abel

theorem actualGraph_observer_pull_second_trace_maximal
    (G : Cov2) (j : SpaceModel→SpaceTimeModel) (V : SpaceTimeModel→SpaceTimeModel)
    (x : SpaceModel) (e : Ix3→SpaceModel) (M : MetricConnectionAt G (j x))
    (hj : ContDiffAt ℝ (1+1) j x) (hV : ContDiffAt ℝ (1+1) V (j x))
    (hNear : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ j y ∧ DifferentiableAt ℝ V (j y))
    (hMax : (∑ i : Ix3,immersionSecond G j x (e i) (e i))=0) :
    (∑ i : Ix3,normCutPullNabla G j (fun y=>normCutPullNabla G j (V∘j) y (e i)) x (e i))=
      ∑ i : Ix3,actualGraphAmbientObserverSecond G V (j x) (fderiv ℝ j x (e i)) (fderiv ℝ j x (e i)) := by
  simp_rw [actualGraph_observer_pull_second_same_ambient G j V x _ _ M hj hV hNear]
  rw [Finset.sum_add_distrib]
  have h0 : (∑ i : Ix3,normChartNabla G V (j x) (immersionSecond G j x (e i) (e i)))=0 := by
    simp_rw [←actualAmbientNablaLinear_apply G V (j x)]
    rw [←map_sum,hMax,map_zero]
  rw [h0,add_zero]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_observer_composite_second_jet
#print axioms EMClassification.Tod4.actualGraph_observer_pull_second_same_ambient
#print axioms EMClassification.Tod4.actualGraph_observer_pull_second_trace_maximal