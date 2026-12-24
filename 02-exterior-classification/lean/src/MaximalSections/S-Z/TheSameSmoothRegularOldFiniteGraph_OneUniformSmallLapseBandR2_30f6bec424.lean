import C30RTod5TheSameActualOddFiniteOldGraphIsSmoothAndMaximalInItsOwnSignedLorentzRoomFromItsTruePositiveHalfAndOriginalJetReserve
import C30RTod5TheActualPositiveGraphPressureSuppliesItsExactUnitNormalFutureRowAndAllThreeTangentOrthogonalities

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

/-- On the actual smooth regular finite graph, its true written lapse
is continuous through the plane. The actual stationary field is
tangent to the trace there, so the lapse vanishes. A genuine compact
buffer of angular feet gives a simultaneous small-radius limit,
without assuming a derivative rate of the old lapse. -/
theorem c30rTod5_the_same_smooth_signed_finite_graph_has_zero_lapse_on_its_true_trace_and_uniform_small_lapse_on_a_compact_regular_band
    (G:Cov2)(w:V→ℝ)(T:E→E)(U:Set V)(W:Set E)(Uo:IsOpen U)
    (wS:ContDiffOn ℝ ∞ w U)(TS:ContDiffOn ℝ ∞ T W)
    (Gs:∀i k,ContDiffOn ℝ ∞ (fun z=>G z i k) W)
    (gd:∀z∈W,IsUnit (G z).det)(sym:∀z∈W,(G z).transpose=G z)
    (K:Set V)(KC:IsCompact K)(KU:K⊆U):
    let j:=actualGraphTiltedRepackImmersion w
    let p:=actualGraphVerticalPhysicalSlope w
    let n:=fun x=>stationaryGraphNormalCoord G p (j x)
    let L:=fun x=>chartB G (j x) (n x) (T (j x))
    MapsTo j U W→(∀x∈U,0<stationaryGraphPressure G p (j x))→
    (∀x∈U,x 0=0→∃v:V,T (j x)=fderiv ℝ j x v)→
    (∀x∈K,0≤x 0→∃a∈K,a 0=0 ∧ dist x a=x 0)→
    ContinuousOn L U ∧ (∀x∈U,x 0=0→L x=0) ∧
    ∀ε>0,∃δ>0,∀x∈K,0≤x 0→x 0<δ→|L x|<ε:=by
  intro j p n L jw pr tang foot
  have jS:ContDiffOn ℝ ∞ j U:=
    actualAxisRepack.symm.contDiff.comp_contDiffOn (wS.prodMk contDiffOn_id)
  have nS:ContDiffOn ℝ ∞ n U:=
    c30rTod5_the_actual_positive_pressure_along_the_same_tilted_graph_makes_its_exact_written_normal_smooth
      G w U W Uo wS Gs (fun z hz=>isUnit_iff_ne_zero.mp (gd z hz)) jw pr
  have ncoeff(i:Ix4):ContDiffOn ℝ ∞ (fun x=>n x i) U:=(axisRead i).contDiff.comp_contDiffOn nS
  have Tcoeff(i:Ix4):ContDiffOn ℝ ∞ (fun x=>T (j x) i) U:=
    (axisRead i).contDiff.comp_contDiffOn (TS.comp jS jw)
  have LC:ContinuousOn L U:=by
    have zc:ContDiffOn ℝ ∞ (fun x=>∑i:Ix4,∑k:Ix4,G (j x) i k*(n x i*T (j x) k)) U:=
      ContDiffOn.sum (fun i _=>ContDiffOn.sum (fun k _=>((Gs i k).comp jS jw).mul ((ncoeff i).mul (Tcoeff k))))
    simpa only [L,chartB_eval] using zc.continuousOn
  have zero(x:V)(hx:x∈U)(h0:x 0=0):L x=0:=by
    obtain ⟨v,vv⟩:=tang x hx h0
    have wd:DifferentiableAt ℝ w x:=(wS.contDiffAt (Uo.mem_nhds hx)).differentiableAt (by simp)
    obtain ⟨_,_,orth⟩:=c30rTod5_the_exact_written_normal_of_every_actual_positive_graph_pressure_is_unit_future_and_orthogonal_to_the_same_graph
      G w x wd (sym _ (jw hx)) (gd _ (jw hx)) (pr x hx)
    change chartB G (j x) (n x) (T (j x))=0
    rw [vv]
    exact orth v
  refine ⟨LC,zero,?_⟩
  intro ε ep
  have uni:=Metric.uniformContinuousOn_iff.mp (KC.uniformContinuousOn_of_continuous (LC.mono KU))
  obtain ⟨δ,δp,hδ⟩:=uni ε ep
  refine ⟨δ,δp,?_⟩
  intro x hx xp xd
  obtain ⟨a,ha,a0,ax⟩:=foot x hx xp
  have small:dist (L x) (L a)<ε:=hδ x hx a ha (by rwa [ax])
  rw [zero a (KU ha) a0,Real.dist_eq,sub_zero] at small
  exact small

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_smooth_signed_finite_graph_has_zero_lapse_on_its_true_trace_and_uniform_small_lapse_on_a_compact_regular_band
