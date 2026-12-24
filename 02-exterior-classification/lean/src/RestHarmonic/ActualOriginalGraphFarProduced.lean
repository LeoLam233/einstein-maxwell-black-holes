import integration_tod3.RestActualOriginalGraphAdaptedBlock

/-! Package the real outer graph from the coordinate pull itself.
The only quantitative graph input is the original end height
estimate on w_o; the h and lapse formulas and their smoothness
are all produced from the one original written physical metric. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford ChartCovariance StationaryRicci
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

def restMassTrueOriginalGraphFarFromHeight
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (t R : ℝ) (R1 : 1≤R)
    (v : SpaceModel→ℝ) (Vh : ContDiffOn ℝ ∞ v (restActualExteriorOpen R))
    (U : Set SpaceTimeModel) (Uo : IsOpen U)
    (πU : MapsTo restActualGraphProjection U (restActualExteriorOpen R))
    (FUV : MapsTo (restActualGraphTimeShear v) U V)
    (tsU : MapsTo (restTimeWrittenSlice t) (restActualExteriorOpen R) U)
    (ribbon : ∀ x : SpaceModel,R<‖x‖→
      ∀ s∈Set.uIcc t (t+v x),restTimeWrittenSlice s x∈V)
    (spacelike : ∀ z∈U,0<(restMassPhysicalSpatialBlock (restActualOriginalAdaptedMetric C v) z).det)
    (W : ℝ) (W0 : 0≤W)
    (Wprice : ∀ x : SpaceModel,R<‖x‖→∀ i,
      |restMassSamePhysicalGraphShift C t v x i|≤W/‖x‖ ∧
      ∀ a,|normCutSpatialPartial (fun y=>restMassSamePhysicalGraphShift C t v y i) x a|≤W/‖x‖^2) :
    RestMassOriginalPhysicalGraphFar C t := by
  let X := restActualExteriorOpen R
  let G := restActualOriginalAdaptedMetric C v
  let j := restActualGraphTimeShear v
  let J := actualChartJacobian j
  let T := restTimeWrittenSlice t
  let h : SpatialCov2 := fun x=>restMassPhysicalSpatialBlock G (T x)
  let N := fun x=>restMassTrueGraphLapse G (T x)
  have XO := rest_actual_exterior_isOpen R
  have js : ContDiffOn ℝ ∞ j U := (rest_actual_graph_time_shear_smooth v X Vh).mono πU
  have Ts : ContDiff ℝ ∞ T :=
    (contDiff_const.add restSpatialToSpaceTime.contDiff :
      ContDiff ℝ ∞ (restTimeWrittenSlice t))
  have vD (x : SpaceModel) (hx : x∈X) : DifferentiableAt ℝ v x :=
    ((Vh x hx).contDiffAt (XO.mem_nhds hx)).differentiableAt (by simp)
  have J1 (z : SpaceTimeModel) (hz : z∈U) : (J z).det=1 := by
    change (actualChartJacobian j z).det=1
    rw [rest_actual_graph_time_shear_true_Jacobian v z (vD _ (πU hz))]
    exact norm_rest_actual_shear_det _
  have Ln (z : SpaceTimeModel) (hz : z∈U) : (G z).det<0 :=
    actual_coordinatePull_negative_det C.metric j z (C.negativeDet (j z) (FUV hz))
      (isUnit_iff_ne_zero.mpr (by rw [J1 z hz]; exact one_ne_zero))
  have Gs (i j' : Ix4) : ContDiffOn ℝ ∞ (fun y=>G y i j') U :=
    actual_coordinatePull_smoothOn C.metric j U V Uo js FUV C.metricSmooth i j'
  have H := rest_mass_true_graph_lapse_and_normal_smooth G U Gs Ln spacelike
  have Tv : MapsTo T X V := fun x hx=>ribbon x hx t left_mem_uIcc
  have metricRead (i j' : Ix4) :
      ContDiffOn ℝ ∞ (fun x=>C.metric (T x) i j') X := (C.metricSmooth i j').comp Ts.contDiffOn Tv
  have f0 (x : SpaceModel) (hx : x∈X) : (-(C.metric (T x) 0 0))≠0 :=
    neg_ne_zero.mpr (C.timelike (T x) (Tv hx)).ne
  have θ (i : Ix3) : ContDiffOn ℝ ∞ (fun x=>restActualPhysicalOrbitShift C.metric (T x) i) X := by
    unfold restActualPhysicalOrbitShift
    exact ((metricRead 0 i.succ).neg).div ((metricRead 0 0).neg) f0
  have wd (i : Ix3) : ContDiffOn ℝ ∞ (fun x=>restMassSamePhysicalGraphShift C t v x i) X := by
    have dv := Vh.fderiv_of_isOpen XO (by simp : ∞+1≤∞)
    exact (dv.clm_apply (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : SpaceModel=>endUnitAxis i) X)).add (θ i)
  have read (x : SpaceModel) (hx : x∈X) :=
    rest_actual_original_adapted_spatial_and_true_lapse C v t x (vD x hx) (ribbon x hx)
      (spacelike (T x) (tsU hx))
  refine {
    R := R
    R1 := R1
    v := v
    N := N
    h := h
    nSmooth := H.1.comp Ts.contDiffOn tsU
    hSmooth := ?_
    detPos := fun x hx=>spacelike (T x) (tsU hx)
    wSmooth := wd
    wBound := W
    wBound_nonneg := W0
    wRates := Wprice
    sameMetric := fun x hx=>(read x hx).2.1
    sameLapse := fun x hx=>(read x hx).2.2 }
  intro i j'
  exact (Gs i.succ j'.succ).comp Ts.contDiffOn tsU

#print axioms restMassTrueOriginalGraphFarFromHeight
end
end EMClassification.Tod3.RestHarmonic
