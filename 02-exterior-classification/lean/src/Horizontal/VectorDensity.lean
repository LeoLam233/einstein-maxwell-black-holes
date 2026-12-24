import C30RSeatHorizontalStationaryFlux
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}

/-- Stationary four-divergence reduced to the density derivative on
the actual (not constant-time) graph. This may be used for the
acceleration as well as for the normal. -/
theorem c30rRealStationaryVectorDivergenceOnTheGivenGraph
    (A:Cov2) (V:SpaceTimeModel→SpaceTimeModel) (w:SpaceModel→ℝ) (b:SpaceModel)
    (wd:DifferentiableAt ℝ w b)
    (jet:MetricJetAt A (c30rHeightPoint w b))
    (sy:(A (c30rHeightPoint w b)).transpose=A (c30rHeightPoint w b)) (det:(A (c30rHeightPoint w b)).det<0)
    (vd:DifferentiableAt ℝ V (c30rHeightPoint w b))
    (st:∀ᶠ t:ℝ in 𝓝 0,A (normChartLine (c30rHeightPoint w b) (eAxis 0) t)=A (c30rHeightPoint w b) ∧ V (normChartLine (c30rHeightPoint w b) (eAxis 0) t)=V (c30rHeightPoint w b)):
    let z:=c30rHeightPoint w b
    let Z:=fun (i:Ix3) (x:SpaceModel)=>chartVolumeDensity A (c30rHeightPoint w x)*V (c30rHeightPoint w x) i.succ
    (∀i,DifferentiableAt ℝ (Z i) b) ∧ chartVolumeDensity A z*chartVectorDivergence A V z=∑i,fderiv ℝ (Z i) b (endUnitAxis i) := by
  intro z Z
  let P:=fun (i:Ix4) (y:SpaceTimeModel)=>chartVolumeDensity A y*V y i
  have d(i:Ix4):DifferentiableAt ℝ (P i) z:=(chartVolume_differentiable A z jet det).mul ((axisRead i).differentiableAt.comp z vd)
  have dt(i:Ix4):fderiv ℝ (P i) z (eAxis 0)=0:=by
    have eq:P i∘normChartLine z (eAxis 0)=ᶠ[𝓝 (0:ℝ)]fun _=>P i z:=by
      filter_upwards [st] with t h;change Real.sqrt |(A (normChartLine z (eAxis 0) t)).det| *(V (normChartLine z (eAxis 0) t)) i=Real.sqrt |(A z).det| *(V z) i;rw [h.1,h.2]
    exact (norm_chart_line_differentiates (P i) (eAxis 0) (d _)).unique ((hasDerivAt_const (0:ℝ) (P i z)).congr_of_eventuallyEq eq)
  let ι:=c30rHeightPoint w
  have di:DifferentiableAt ℝ ι b:=actualAxisRepack.symm.toContinuousLinearMap.differentiableAt.comp b (wd.prodMk differentiableAt_id)
  have sp(i:Ix3):fderiv ℝ (Z i) b (endUnitAxis i)=chartPartial (P i.succ) z i.succ:=by
    change fderiv ℝ (P i.succ∘ι) b (endUnitAxis i)=_;rw [fderiv_comp b (d _) di]
    change fderiv ℝ (P i.succ) z (fderiv ℝ ι b (endUnitAxis i))=_
    rw [c30rTrueTangentColumnOfHeight w b wd i,c30rGraphTangentColumn,map_add,map_smul,dt,smul_zero,add_zero];rfl
  have aw:=chartVolume_weighted_actual A V z jet sy det (fun i=>(axisRead i).differentiableAt.comp z vd)
  change (∑i,chartPartial (P i) z i)=chartVolumeDensity A z*chartVectorDivergence A V z at aw
  rw [Fin.sum_univ_succ,show chartPartial (P 0) z 0=0 from dt 0,zero_add] at aw
  refine ⟨?_,by simpa only [sp] using aw.symm⟩
  intro i;change DifferentiableAt ℝ (P i.succ∘ι) b;exact (d i.succ).comp b di

#print axioms c30rRealStationaryVectorDivergenceOnTheGivenGraph
end
end EMClassification.Tod4


