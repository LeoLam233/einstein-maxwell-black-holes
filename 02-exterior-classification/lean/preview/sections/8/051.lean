import GEODESIC_ACTUAL_RICCI_SCREEN_R2
import TOD6_HORIZON_CHART_BILINEAR_DETERMINANT_INJECTIVE
import TOD2_CORNER_GNC_ACTUAL_CHRISTOFFEL_MATCHES_AFFINE_NORMAL_CURL_R4
import integration_tod3.StationaryActualGenericChartMetric
open Set Filter Function Topology
open scoped Manifold ContDiff Topology
namespace EMClassification.C30RSeatEnds
open EMClassification Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option maxHeartbeats 0

private theorem actual_axis_partial_of_constant_trace
    (W:Set SpaceTimeModel)(wo:IsOpen W)(z:SpaceTimeModel)(hz:z∈W)(zr:axisRead 1 z=0)
    (f:SpaceTimeModel→ℝ)(diff:DifferentiableAt ℝ f z)(c:ℝ)
    (trace:∀w∈W,axisRead 1 w=0→f w=c)(a:Ix4)(ha:a≠1):chartPartial f z a=0:=by
  let l:=fun t:ℝ=>z+t • eAxis a
  have ld:HasDerivAt l (eAxis a) 0:=by
    simpa only [l,one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (eAxis a)).const_add z
  have l0:l 0=z:=by simp [l]
  have nh:W∈𝓝 (l 0):=by rw [l0];exact wo.mem_nhds hz
  have stay:∀ᶠt in 𝓝 (0:ℝ),l t∈W:=ld.continuousAt.preimage_mem_nhds nh
  have axis(t:ℝ):axisRead 1 (l t)=0:=by
    change axisRead 1 (z+t • eAxis a)=0
    rw [map_add,map_smul,zr]
    simp [axisRead,eAxis,ha,Ne.symm ha]
  have tr:(fun t=>f (l t))=ᶠ[𝓝 (0:ℝ)]fun _=>c:=by
    filter_upwards [stay] with t ht;exact trace _ ht (axis t)
  have real:=diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 ld l0.symm
  exact real.unique ((hasDerivAt_const (0:ℝ) c).congr_of_eventuallyEq tr)

/-- On an actual four-dimensional coordinate room with its own
connection, tangential differentiation of the null first row plus the
vanishing angular second form gives ∇_a k=η_a k. In Ric(k,A), the
two screen diagonal entries are zero by this line identity on the
whole sheet. The *transverse* diagonal vanishes by metric skewness,
not by differentiating any equation off the sheet. -/
theorem the_mixed_Ricci_component_on_the_same_actual_totally_geodesic_null_sheet_is_exactly_its_own_normal_connection_curl
    (W:Set SpaceTimeModel)(wo:IsOpen W)(G:Cov2)(mc:∀x∈W,MetricConnectionAt G x)
    (det:∀x∈W,(G x).det≠0)
    (first:∀x∈W,axisRead 1 x=0→∀u,chartB G x (eAxis 0) u=u 1)
    (trans:∀x∈W,axisRead 1 x=0→∀u,chartB G x u (eAxis 1)=u 0)
    (second:∀x∈W,axisRead 1 x=0→∀i j:Ix4,gncScreenSlot i→gncScreenSlot j→christoffel G x 1 i j=0)
    (x:SpaceTimeModel)(hx:x∈W)(xr:axisRead 1 x=0)(i:Ix4)(hi:gncScreenSlot i):
    chartPartial (fun z=>christoffel G z 0 i 0) x 0-chartPartial (fun z=>christoffel G z 0 0 0) x i=ricci G x 0 i:=by
  let η:=fun a z=>christoffel G z 0 a 0
  have shape(y)(hy:y∈W)(yr:axisRead 1 y=0)(a:Ix4)(atg:a≠1):
      chartGamma G y (eAxis a) (eAxis 0)=η a y • eAxis 0:=by
    let h:=mc y hy
    have zero(d j:Ix4)(dt:d≠1):
        fderiv ℝ (fun w=>chartB G w (eAxis 0) (eAxis j)) y (eAxis d)=0:=
      actual_axis_partial_of_constant_trace W wo y hy yr _
        (((h.B.differentiableAt (by decide)).clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _))
        (eAxis j 1) (fun w hw wr=>first w hw wr _) d dt
    have rad(j:Ix4)(jt:j≠1):chartGamma G y (eAxis 0) (eAxis j) 1=0:=by
      have P:=h.metric_scalar (eAxis j) (eAxis 0) (eAxis 0)
      rw [zero j 0 jt,h.symm _ (eAxis 0)] at P
      simp only [first y hy yr] at P
      linarith only [P]
    have any(d j:Ix4)(dt:d≠1)(jt:j≠1):chartGamma G y (eAxis j) (eAxis d) 1=0:=by
      by_cases j0:j=0
      · subst j;exact rad d dt
      by_cases d0:d=0
      · subst d;rw [h.torsion];exact rad j jt
      have angular(b:Ix4)(nz:b≠0)(nr:b≠1):gncScreenSlot b:=by
        fin_cases b <;> simp_all [gncScreenSlot]
      rw [chartGamma_axes];exact second y hy yr j d (angular j j0 jt) (angular d d0 dt)
    have pair(j:Ix4)(jt:j≠1):chartB G y (chartGamma G y (eAxis a) (eAxis 0)) (eAxis j)=0:=by
      have P:=h.metric_scalar (eAxis a) (eAxis 0) (eAxis j)
      rw [zero a j atg,first y hy yr,any a j atg jt,add_zero] at P
      rw [h.torsion];exact P.symm
    apply horizon_chartB_injective_of_det G y (isUnit_iff_ne_zero.mpr (det y hy))
    apply ContinuousLinearMap.ext
    intro u
    have axis(j:Ix4):
        chartB G y (chartGamma G y (eAxis a) (eAxis 0)) (eAxis j)=chartB G y (η a y • eAxis 0) (eAxis j):=by
      by_cases jr:j=1
      · subst j;rw [trans y hy yr,trans y hy yr,chartGamma_axes]
        simp [η,eAxis]
      · rw [pair j jr,map_smul,ContinuousLinearMap.smul_apply,first y hy yr]
        simp [eAxis,jr,Ne.symm jr]
    calc
      _ = ∑ j,u j*(chartB G y (chartGamma G y (eAxis a) (eAxis 0)) (eAxis j)):=by
        conv_lhs=>rw [←sum_smul_eAxis u]
        simp only [map_sum,map_smul,smul_eq_mul]
      _ = ∑ j,u j*(chartB G y (η a y • eAxis 0) (eAxis j)):=Finset.sum_congr rfl (fun j _=>congrArg (u j*·) (axis j))
      _ = _:=by
        conv_rhs=>rw [←sum_smul_eAxis u]
        simp only [map_sum,map_smul,smul_eq_mul]
  have sh(y)(hy:y∈W)(yr:axisRead 1 y=0)(a:Ix4)(atg:a≠1):
      chartGamma G y (eAxis 0) (eAxis a)=η a y • eAxis 0:=
    ((mc y hy).torsion _ _).trans (shape y hy yr a atg)
  let h:=mc x hx
  have it:i≠1:=by rcases hi with rfl|rfl <;> decide
  have pull(a k:Ix4)(atg:a≠1):
      chartR G x (eAxis a) (eAxis i) (eAxis 0) k =
        chartPartial (fun y=>christoffel G y k 0 i) x a -
        chartPartial (fun y=>christoffel G y k 0 a) x i:=by
    have products:chartGamma G x (eAxis a) (chartGamma G x (eAxis 0) (eAxis i))=
        chartGamma G x (eAxis i) (chartGamma G x (eAxis 0) (eAxis a)):=by
      rw [sh x hx xr i it,sh x hx xr a atg,map_smul,map_smul,shape x hx xr a atg,shape x hx xr i it]
      simp only [smul_smul,mul_comm]
    simp only [chartR,products,add_sub_cancel_right,PiLp.sub_apply,chartGamma_partial G x h.Γ]
  have coeff(k j:Ix4):DifferentiableAt ℝ (fun y=>christoffel G y k 0 j) x:=by
    have tr:(fun y=>christoffel G y k 0 j)=fun y=>axisRead k (chartGamma G y (eAxis 0) (eAxis j)):=funext fun y=>(chartGamma_axes G y k 0 j).symm
    rw [tr];exact (axisRead k).differentiableAt.comp x ((h.Γ.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _))
  have d0(k j a:Ix4)(kn:k≠0)(jt:j≠1)(atg:a≠1):chartPartial (fun y=>christoffel G y k 0 j) x a=0:=by
    apply actual_axis_partial_of_constant_trace W wo x hx xr _ (coeff k j) 0 _ a atg
    intro y hy yr;rw [←chartGamma_axes G y k 0 j,sh y hy yr j jt]
    simp [eAxis,kn,Ne.symm kn]
  have screen(a:Ix4)(an:a≠0)(atg:a≠1):chartR G x (eAxis a) (eAxis i) (eAxis 0) a=0:=by
    rw [pull a a atg,d0 a i a an it atg,d0 a a i an atg it,sub_self]
  have neighborhood:∀ᶠ y in 𝓝 x,MetricConnectionAt G y:=by
    filter_upwards [wo.eventually_mem hx] with y hy
    exact mc y hy
  have normal:chartR G x (eAxis 1) (eAxis i) (eAxis 0) 1=0:=by
    simpa only [first x hx xr] using h.perp neighborhood (eAxis 1) (eAxis i) (eAxis 0)
  have eq:(fun y=>christoffel G y 0 0 i)=ᶠ[𝓝 x](fun y=>christoffel G y 0 i 0):=by
    filter_upwards [wo.mem_nhds hx] with y hy
    rw [←chartGamma_axes G y 0 0 i,←chartGamma_axes G y 0 i 0,(mc y hy).torsion]
  have same:chartPartial (fun y=>christoffel G y 0 0 i) x 0 =
      chartPartial (fun y=>christoffel G y 0 i 0) x 0:=congrArg (fun L:SpaceTimeModel→L[ℝ]ℝ=>L (eAxis 0)) eq.fderiv_eq
  have tr:=chartR_axis_trace G x h.Γ 0 i
  rw [Fin.sum_univ_four,normal,screen 2 (by decide) (by decide),screen 3 (by decide) (by decide)] at tr
  simpa only [add_zero,pull 0 0 (by decide),same] using tr

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_mixed_Ricci_component_on_the_same_actual_totally_geodesic_null_sheet_is_exactly_its_own_normal_connection_curl
