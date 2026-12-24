import C30RTod5TheSameNativeStationaryCartesianFluxAndItsTrueAffineDilationShareTheirUnweightedMaximalEquationR2
import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2
import integration_tod3.RestActualTimelikeCoefficientDomain

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ

def c30rTod5OldStationaryMetricPressure (a:Mat×V):ℝ:=
  stationaryGraphPressure (fun _=>a.1) (fun _ j=>a.2 j) (0:E)
def c30rTod5OldStationaryMetricFlux (i:Ix3)(a:Mat×V):ℝ:=
  c30rTod5OldHarmonicCartesianFlux (fun _=>a.1) i (0,a.2)
def c30rTod5OldStationaryMetricPressureDomain:Set (Mat×V):=
  {a|a.1.det<0 ∧ 0<c30rTod5OldStationaryMetricPressure a}

theorem c30rTod5_the_real_cartesian_flux_is_an_exact_composition_with_the_same_smooth_metric_slope_map
    (B:V→Mat)(i:Ix3)(x p:V):
    c30rTod5OldHarmonicCartesianFlux B i (x,p)=c30rTod5OldStationaryMetricFlux i (B x,p):=rfl

/-- The open coordinate domain for the actual stationary flux
keeps every metric coefficient and the whole genuine slope.
Smoothness is proved for the original inverse and density formula,
not assumed for a proxy equation or for a frozen spatial derivative. -/
theorem c30rTod5_the_actual_cartesian_stationary_flux_has_one_open_smooth_metric_pressure_domain :
    let O:=c30rTod5OldStationaryMetricPressureDomain
    IsOpen O ∧
    ContDiffOn ℝ ∞ c30rTod5OldStationaryMetricPressure O ∧
    ∀ i,ContDiffOn ℝ ∞ (c30rTod5OldStationaryMetricFlux i) O:=by
  intro O
  let U:Set (Mat×V):={a|a.1.det<0}
  let s:=fun (a:Mat×V)=>a.1
  let q:=fun (a:Mat×V)=>(a.1)⁻¹
  let p:=fun (a:Mat×V)(i:Ix3)=>a.2 i
  have G:ContDiff ℝ ∞ s:=contDiff_fst
  have gc (i j:Ix4):ContDiff ℝ ∞ (fun (a:Mat×V)=>a.1 i j):=
    (restMetric_entry_contDiff i j).comp G
  have det:ContDiffOn ℝ ∞ (fun a:Mat×V=>a.1.det) univ:=
    actualMatrix_det_contDiffOn univ s (fun i j=>(gc i j).contDiffOn)
  have D:Continuous (fun a:Mat×V=>a.1.det):=
    continuousOn_univ.mp det.continuousOn
  have Uo:IsOpen U:=isOpen_lt D continuous_const
  have Q (i j:Ix4):ContDiffOn ℝ ∞ (fun a=>q a i j) U:=
    actualMatrix_inverse_coefficient_contDiffOn U s (fun i j=>(gc i j).contDiffOn)
      (fun a h=>ne_of_lt h) i j
  have P (i:Ix3):ContDiffOn ℝ ∞ (fun a=>p a i) U:=by
    let L:V→L[ℝ]ℝ:=EuclideanSpace.proj i
    change ContDiffOn ℝ ∞ (L ∘ (Prod.snd:Mat×V→V)) U
    exact (L.contDiff.comp contDiff_snd).contDiffOn
  have fs (f:Ix3→Mat×V→ℝ)(h:∀i,ContDiffOn ℝ ∞ (f i) U):
      ContDiffOn ℝ ∞ (fun a=>∑i:Ix3,f i a) U:=by
    classical
    have b (S:Finset Ix3):ContDiffOn ℝ ∞ (fun a=>∑i∈S,f i a) U:=by
      induction S using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c:=(0:ℝ)))
      | @insert i S hi IH =>
        simp only [Finset.sum_insert hi]
        exact (h i).add IH
    exact b Finset.univ
  have row (i:Ix4):ContDiffOn ℝ ∞ (fun a=>∑j:Ix3,q a i j.succ*p a j) U:=
    fs _ (fun j=>(Q i j.succ).mul (P j))
  have sum:ContDiffOn ℝ ∞ (fun a=>∑i:Ix3,(∑j:Ix3,q a i.succ j.succ*p a j)*p a i) U:=
    fs _ (fun i=>(row i.succ).mul (P i))
  have PS:ContDiffOn ℝ ∞ c30rTod5OldStationaryMetricPressure U:=by
    have H:=(((Q 0 0).sub ((contDiffOn_const (c:=(2:ℝ))).mul (row 0))).add sum).neg
    apply H.congr
    intro a _
    unfold c30rTod5OldStationaryMetricPressure stationaryGraphPressure q p
    simp only [Fin.sum_univ_three] <;> ring
  have sub:O⊆U:=fun a h=>h.1
  have Oo:IsOpen O:=isOpen_iff_mem_nhds.mpr (fun a A=>by
    have c:ContinuousAt c30rTod5OldStationaryMetricPressure a:=
      (PS.contDiffAt (Uo.mem_nhds (sub A))).continuousAt
    have Pp:∀ᶠ z in 𝓝 a,0<c30rTod5OldStationaryMetricPressure z:=
      c.eventually (Ioi_mem_nhds A.2)
    filter_upwards [Pp,Uo.eventually_mem (sub A)] with z zp zU
    exact ⟨zU,zp⟩)
  have PSO:=PS.mono sub
  refine ⟨Oo,PSO,fun i=>?_⟩
  have detS:ContDiffOn ℝ ∞ (fun a:Mat×V=>Real.sqrt (-a.1.det)) O:=
    (det.mono (subset_univ O)).neg.sqrt (fun a A=>(neg_pos.mpr A.1).ne')
  have root:ContDiffOn ℝ ∞ (fun a=>Real.sqrt (c30rTod5OldStationaryMetricPressure a)) O:=
    PSO.sqrt (fun a A=>(show 0<c30rTod5OldStationaryMetricPressure a from A.2).ne')
  have h:=detS.mul ((((row i.succ).sub (Q i.succ 0)).mono sub).div root
    (fun a A=>(Real.sqrt_pos.mpr A.2).ne'))
  apply h.congr
  intro a A
  unfold c30rTod5OldStationaryMetricFlux c30rTod5OldHarmonicCartesianFlux
    stationaryGraphSpatialFlux stationaryGraphNormalCoord chartVolumeDensity q p
  rw [abs_of_neg A.1] <;> rfl

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_real_cartesian_flux_is_an_exact_composition_with_the_same_smooth_metric_slope_map
#print axioms EMClassification.Tod4.c30rTod5_the_actual_cartesian_stationary_flux_has_one_open_smooth_metric_pressure_domain
