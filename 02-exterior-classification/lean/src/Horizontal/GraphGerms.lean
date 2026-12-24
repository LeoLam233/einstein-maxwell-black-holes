import C30RSeatHorizontalMarked
import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_CONORMAL_FLUX_R3
import TOD4_HORIZONTAL_SHARP_ACTUAL_MAXIMAL_FLUX_R4

namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section

def c30rHeightPoint (w : SpaceModel→ℝ) (x : SpaceModel) : SpaceTimeModel := actualAxisRepack.symm (w x,x)
def c30rHeightSlope (w : SpaceModel→ℝ) : GraphSlopeField :=
  fun z i=>fderiv ℝ w (actualAxisRepack z).2 (endUnitAxis i)

theorem c30rHeightPoint_spatial (w : SpaceModel→ℝ) (x : SpaceModel) :
    (actualAxisRepack (c30rHeightPoint w x)).2=x := by simp [c30rHeightPoint]

theorem c30rHeightSlope_germ (u v : SpaceModel→ℝ) (x : SpaceModel) (uv : u=ᶠ[𝓝 x]v) :
    c30rHeightPoint u x=c30rHeightPoint v x ∧
    c30rHeightSlope u=ᶠ[𝓝 (c30rHeightPoint u x)]c30rHeightSlope v := by
  have ev : ∀ᶠ q in 𝓝 x,u=ᶠ[𝓝 q]v := eventually_eventually_nhds.mpr uv
  have proj : Tendsto (fun z : SpaceTimeModel=>(actualAxisRepack z).2) (𝓝 (c30rHeightPoint u x)) (𝓝 x) := by
    rw [←c30rHeightPoint_spatial u x]
    exact (continuous_snd.comp actualAxisRepack.continuous).continuousAt
  refine ⟨congrArg (fun d=>actualAxisRepack.symm (d,x)) uv.eq_of_nhds,?_⟩
  filter_upwards [proj.eventually ev] with z eq
  funext i
  exact congrArg (fun A : SpaceModel→L[ℝ]ℝ=>A (endUnitAxis i)) eq.fderiv_eq

theorem c30rGraphNormal_germ (G : Cov2) (p q : GraphSlopeField) (z : SpaceTimeModel) (pq : p=ᶠ[𝓝 z]q) :
    stationaryGraphNormalCoord G p=ᶠ[𝓝 z]stationaryGraphNormalCoord G q := by
  filter_upwards [pq] with y hy
  unfold stationaryGraphNormalCoord stationaryGraphPressure
  rw [hy]

theorem c30rTrueDivergence_germ (G : Cov2) (X Y : SpaceTimeModel→SpaceTimeModel) (z : SpaceTimeModel)
    (h : X=ᶠ[𝓝 z]Y) : chartVectorDivergence G X z=chartVectorDivergence G Y z := by
  have dv (i : Ix4) : chartPartial (fun t=>X t i) z i=chartPartial (fun t=>Y t i) z i := by
    have e : (fun t=>X t i)=ᶠ[𝓝 z](fun t=>Y t i) := h.mono (fun t eq=>congrArg (fun w : SpaceTimeModel=>w i) eq)
    unfold chartPartial
    rw [e.fderiv_eq]
  simp only [chartVectorDivergence,dv,h.eq_of_nhds]

def c30rTrueSharpGraphEquation (G : Cov2) (w : SpaceModel→ℝ) (x : SpaceModel) : Prop :=
  chartVectorDivergence G (stationaryGraphNormalCoord G (c30rHeightSlope w)) (c30rHeightPoint w x)=0

theorem c30rTrueSharpGraphEquation_congr (G : Cov2) (u v : SpaceModel→ℝ) (x : SpaceModel) (uv : u=ᶠ[𝓝 x]v) :
    c30rTrueSharpGraphEquation G u x ↔ c30rTrueSharpGraphEquation G v x := by
  obtain ⟨j,sl⟩ := c30rHeightSlope_germ u v x uv
  have d := c30rTrueDivergence_germ G _ _ _ (c30rGraphNormal_germ G _ _ _ sl)
  unfold c30rTrueSharpGraphEquation
  rw [d,j]

theorem c30rTrueGraphPressure_germ (G : Cov2) (u v : SpaceModel→ℝ) (x : SpaceModel) (uv : u=ᶠ[𝓝 x]v) :
    stationaryGraphPressure G (c30rHeightSlope u) (c30rHeightPoint u x)=stationaryGraphPressure G (c30rHeightSlope v) (c30rHeightPoint v x) := by
  obtain ⟨j,sl⟩ := c30rHeightSlope_germ u v x uv
  unfold stationaryGraphPressure
  rw [sl.eq_of_nhds,j]

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- Actual settled stationary product from the physical original end.
The point and all four tangent columns are read in the original M. -/
def c30rSourceRoom (D : RestActualOriginalPhysicalEndReceipt H τ) (p : OrbitSpace H.flow H.outside) (z : SpaceTimeModel) : M :=
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  (D.product ((actualAxisRepack z).1,(extChartAt CutModel p).symm (actualAxisRepack z).2)).val

def c30rSourceMetric (D : RestActualOriginalPhysicalEndReceipt H τ) (p : OrbitSpace H.flow H.outside) : Cov2 :=
  fun z=>Matrix.of (fun i j=>
    H.g (c30rSourceRoom D p z) ((mfderiv STModel STModel (c30rSourceRoom D p) z) (eAxis i))
      ((mfderiv STModel STModel (c30rSourceRoom D p) z) (eAxis j)))

def c30rSourceLambda (s : ℝ) : ℝ := (1-s)/(1+s)

def c30rSourceL (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : OrbitSpace H.flow H.outside) (s : ℝ) (z : SpaceTimeModel) : ℝ :=
  let y := c30rSourceRoom D p z
  actualPhysicalD H Q.a Q.b Q.ψ s y/(1-c30rSourceLambda s*(-H.g y (H.T y) (H.T y)))

def c30rGSharpFromOriginal (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : OrbitSpace H.flow H.outside) (s : ℝ) : Cov2 :=
  fun z=>horizontalSharpMetric (c30rSourceMetric D p z) stationTime (c30rSourceLambda s)
    ((c30rSourceL D Q p s z)^(-(2/3):ℝ)*actualPhysicalD H Q.a Q.b Q.ψ s (c30rSourceRoom D p z))

theorem c30rSourceRoom_reads_graph_event (D : RestActualOriginalPhysicalEndReceipt H τ)
    (p : OrbitSpace H.flow H.outside) (u : OrbitSpace H.flow H.outside→ℝ) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let q := (extChartAt CutModel p) p
    c30rSourceRoom D p (c30rHeightPoint (u∘(extChartAt CutModel p).symm) q)=(D.product (u p,p)).val := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro q
  have hit : (extChartAt CutModel p).symm q=p := (extChartAt CutModel p).left_inv (mem_extChartAt_source p)
  change (D.product ((actualAxisRepack (actualAxisRepack.symm (_,q))).1,(extChartAt CutModel p).symm (actualAxisRepack (actualAxisRepack.symm (_,q))).2)).val=_
  simp only [ContinuousLinearEquiv.apply_symm_apply,Function.comp_apply,hit]

#print axioms c30rTrueSharpGraphEquation_congr
#print axioms c30rTrueGraphPressure_germ
#print axioms c30rSourceRoom_reads_graph_event
end
end EMClassification.Tod4
