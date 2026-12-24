import C30RSeatHorizontalAmbientShape
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



/-- Translating an actual differentiable germ does not change its
Jacobian; both base points and the actual translation are visible. -/
theorem c30rWrittenJetUnchangedByARealTranslation {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f:SpaceTimeModel→V) (z v:SpaceTimeModel) (jet:DifferentiableAt ℝ f (z+v))
    (eq:∀ᶠ x in 𝓝 z,f (x+v)=f x):fderiv ℝ f (z+v)=fderiv ℝ f z := by
  have e:(fun x:SpaceTimeModel=>f (x+v))=ᶠ[𝓝 z]f:=eq
  have s:HasFDerivAt (fun x:SpaceTimeModel=>x+v) (ContinuousLinearMap.id ℝ SpaceTimeModel) z:=(hasFDerivAt_id z).add_const v
  have h:=(jet.hasFDerivAt.comp z s).fderiv
  rw [ContinuousLinearMap.comp_id] at h
  exact h.symm.trans e.fderiv_eq

theorem c30rTranslatedMetricJetReadsTheSameAcceleration (A:Cov2) (n:SpaceTimeModel→SpaceTimeModel) (z v:SpaceTimeModel)
    (aj:MetricJetAt A (z+v)) (nj:DifferentiableAt ℝ n (z+v))
    (eq:∀ᶠ y in 𝓝 z,A (y+v)=A y ∧ n (y+v)=n y):
    chartCovariantVectorSlot A n (z+v) (n (z+v))=chartCovariantVectorSlot A n z (n z) := by
  obtain ⟨a0,n0⟩:=eq.self_of_nhds
  have dn:=c30rWrittenJetUnchangedByARealTranslation n z v nj (eq.mono (fun _ t=>t.2))
  have pd(i j k:Ix4):chartPartial (fun y=>A y i j) (z+v) k=chartPartial (fun y=>A y i j) z k:=by
    apply DFunLike.congr_fun
    exact c30rWrittenJetUnchangedByARealTranslation _ z v (aj i j) (eq.mono (fun _ e=>congrArg (fun m:R4=>m i j) e.1))
  have chr(i j k:Ix4):christoffel A (z+v) i j k=christoffel A z i j k:=by simp only [christoffel,a0,pd]
  have cg:chartGamma A (z+v)=chartGamma A z:=by simp only [chartGamma,chr]
  simp only [chartCovariantVectorSlot_apply,dn,cg,n0]

theorem c30rRealStationaryMetricPreservesItsOwnAcceleration (A:Cov2) (n:SpaceTimeModel→SpaceTimeModel) (z:SpaceTimeModel)
    (ac:ContDiffAt ℝ 1 A z) (nc:ContDiffAt ℝ 1 n z)
    (st:∀ᶠ t:ℝ in 𝓝 0,∀ᶠ x in 𝓝 z,A (x+t • eAxis 0)=A x ∧ n (x+t • eAxis 0)=n x):
    let V:=fun y=>chartCovariantVectorSlot A n y (n y)
    ∀ᶠ t:ℝ in 𝓝 0,A (normChartLine z (eAxis 0) t)=A z ∧ V (normChartLine z (eAxis 0) t)=V z := by
  intro V
  have mv:Tendsto (fun t:ℝ=>z+t • eAxis 0) (𝓝 0) (𝓝 z):=by
    have ct:Continuous (fun t:ℝ=>z+t • eAxis 0):=continuous_const.add (continuous_id.smul continuous_const)
    have y:Tendsto (fun t:ℝ=>z+t • eAxis 0) (𝓝 0) (𝓝 (z+(0:ℝ) • eAxis 0)):=ct.continuousAt.tendsto;simpa only [zero_smul,add_zero] using y
  filter_upwards [st,mv.eventually (ac.eventually (by norm_num)),mv.eventually (nc.eventually (by norm_num))] with t h atime ntime
  exact ⟨h.self_of_nhds.1,c30rTranslatedMetricJetReadsTheSameAcceleration A n z _ (fun i j=>(contDiffAt_pi.mp (contDiffAt_pi.mp atime i) j).differentiableAt (by norm_num)) (ntime.differentiableAt (by norm_num)) h⟩

#print axioms c30rRealStationaryMetricPreservesItsOwnAcceleration
end
end EMClassification.Tod4

