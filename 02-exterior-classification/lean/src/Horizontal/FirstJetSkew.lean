import C30RSeatHorizontalRankDivergence
import C30RSeatHorizontalAmbientShape
import TOD4_HORIZONTAL_AMBIENT_KOSZUL_R2
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



/-- Full first derivative of a physical pairing along a true line for
a C¹ metric; no twice differentiable canonical metric is required. -/
theorem c30rNativeLeviCivitaPairAlong (A:Cov2) (V W:SpaceTimeModel→SpaceTimeModel) (x U:SpaceTimeModel)
    (jet:MetricJetAt A x) (det:(A x).det≠0) (sy:∀z,(A z).transpose=A z) (vd:DifferentiableAt ℝ V x) (wd:DifferentiableAt ℝ W x):
    HasDerivAt (fun t:ℝ=>let y:=x+t • U;chartB A y (V y) (W y))
      (chartB A x (chartCovariantVectorSlot A V x U) (W x)+chartB A x (V x) (chartCovariantVectorSlot A W x U)) 0 := by
  let γ:=fun t:ℝ=>x+t • U
  have dγ:HasDerivAt γ U 0:=by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const U).const_add x
  have z:γ 0=x:=by simp [γ]
  have vγ:HasDerivAt (V∘γ) (fderiv ℝ V x U) 0:=vd.hasFDerivAt.comp_hasDerivAt_of_eq 0 dγ z.symm
  have wγ:HasDerivAt (W∘γ) (fderiv ℝ W x U) 0:=wd.hasFDerivAt.comp_hasDerivAt_of_eq 0 dγ z.symm
  have d:=chartB_along A γ (V∘γ) (W∘γ) (z.symm ▸ jet) dγ vγ wγ
  simp only [Function.comp_apply,z] at d
  have sym:=c30rJetMetricPairSym A x (sy x)
  have slot (y:SpaceTimeModel) (i j:Ix4):A y i j=A y j i:=congrArg (fun a:R4=>a j i) (sy y)
  rw [chartGamma_compatible det slot sym] at d
  change HasDerivAt (fun t:ℝ=>chartB A (γ t) (V (γ t)) (W (γ t))) _ 0
  convert d using 1
  simp only [chartCovariantVectorSlot_apply,map_add,_root_.add_apply];ring

theorem c30rGradientPairZeroAt (A:Cov2) (V W:SpaceTimeModel→SpaceTimeModel) (x U:SpaceTimeModel)
    (jet:MetricJetAt A x) (det:(A x).det≠0) (sy:∀z,(A z).transpose=A z) (vd:DifferentiableAt ℝ V x) (wd:DifferentiableAt ℝ W x)
    (perp:∀ᶠ y in 𝓝 x,chartB A y (V y) (W y)=0):
    chartB A x (chartCovariantVectorSlot A V x U) (W x)+chartB A x (V x) (chartCovariantVectorSlot A W x U)=0 := by
  let γ:=fun t:ℝ=>x+t • U
  have dγ:HasDerivAt γ U 0:=by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const U).const_add x
  have mo:Tendsto γ (𝓝 0) (𝓝 x):=by simpa [γ] using dγ.continuousAt.tendsto
  exact (c30rNativeLeviCivitaPairAlong A V W x U jet det sy vd wd).unique ((hasDerivAt_const (0:ℝ) 0).congr_of_eventuallyEq (mo.eventually perp))

/-- The actual antisymmetric part of the covariant normal gradient is
priced by the true geometric bracket, without taking it as a component
of the derivative or assuming curvature/connection records. -/
theorem c30rFirstJetHorizontalSkew (A:Cov2) (n U V:SpaceTimeModel→SpaceTimeModel) (x Y:SpaceTimeModel)
    (jet:MetricJetAt A x) (det:(A x).det≠0) (sy:∀z,(A z).transpose=A z)
    (nd:DifferentiableAt ℝ n x) (ud:DifferentiableAt ℝ U x) (vd:DifferentiableAt ℝ V x)
    (u0:∀ᶠ y in 𝓝 x,chartB A y (n y) (U y)=0) (v0:∀ᶠ y in 𝓝 x,chartB A y (n y) (V y)=0)
    (c:ℝ) (br:chartTrueFieldBracket U V x=c • Y):
    chartB A x (chartCovariantVectorSlot A n x (U x)) (V x)-chartB A x (chartCovariantVectorSlot A n x (V x)) (U x)=(-chartB A x (n x) Y)*c := by
  let D:=chartCovariantVectorSlot A
  have l:=c30rGradientPairZeroAt A n V x (U x) jet det sy nd vd v0
  have r:=c30rGradientPairZeroAt A n U x (V x) jet det sy nd ud u0
  have tor:chartGamma A x (U x) (V x)=chartGamma A x (V x) (U x):=by
    apply chartGamma_symm
    intro i j k
    rw [show (fun y=>A y i j)=(fun y=>A y j i) from funext (fun y=>congrArg (fun a:R4=>a j i) (sy y))]
  have diff:D V x (U x)-D U x (V x)=c • Y:=by
    change fderiv ℝ V x (U x)+chartGamma A x (U x) (V x)-(fderiv ℝ U x (V x)+chartGamma A x (V x) (U x))=_
    rw [tor,add_sub_add_right_eq_sub]
    exact br
  have pr:=congrArg (chartB A x (n x)) diff
  simp only [map_sub,map_smul,smul_eq_mul] at pr
  change chartB A x (D n x (U x)) (V x)-chartB A x (D n x (V x)) (U x)=_
  change chartB A x (D n x (U x)) (V x)+chartB A x (n x) (D V x (U x))=0 at l
  change chartB A x (D n x (V x)) (U x)+chartB A x (n x) (D U x (V x))=0 at r
  linear_combination l-r-pr

#print axioms c30rFirstJetHorizontalSkew
end
end EMClassification.Tod4
