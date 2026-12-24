import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_CONORMAL_FLUX_R3
import TOD4_TOD5_GRAPH_ACTUAL_NONDEGENERATE_REFLECTED_FACE_LAPSE_DECAYS_IN_OWN_BOOST_RADIUS_R3
import C30RTod6UnequalPositiveUnits
namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Topology ClassificationInput Tod4 Tod3.ChartCovariance Tod3.SpinClifford
open scoped BigOperators Matrix Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

/-- The lapse here is a covariant pairing with the *unit normal of the
specified graph*: the coefficient in the older scalar boundary estimate is
not a free parameter. This identity works also for an angular component
of the Killing field, without assuming a diagonal metric. -/
theorem c30rTod6_pairing_the_native_graph_normal_with_any_original_stationary_column_recovers_its_own_full_graph_conormal
 (G:Cov2)(P:GraphSlopeField)(z V:E)(sym:∀i j,G z i j=G z j i)(nd:IsUnit (G z).det):
 -chartB G z (stationaryGraphNormalCoord G P z) V=
 (V 0-∑i:Ix3,P z i*V i.succ)/Real.sqrt (stationaryGraphPressure G P z):=by
 let B:=G z;let a:=actualFillingTimeGraphConormal (P z)
 let R:=Real.sqrt (stationaryGraphPressure G P z)
 let n:=stationaryGraphNormalCoord G P z
 have raised(i:Ix4):n i= -(B⁻¹.mulVec a i)/R:=actualFilling_true_normal_same_full_conormal_raised G P z i
 have cancel:B.mulVec (B⁻¹.mulVec a)=a:=by
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv B nd,Matrix.one_mulVec]
 have row(j:Ix4):∑i:Ix4,B i j*(B⁻¹.mulVec a i)=a j:=by
  have q:=congrFun cancel j
  change ∑i:Ix4,B j i*(B⁻¹.mulVec a i)=a j at q
  exact (Finset.sum_congr rfl (fun i _=>by rw [show B i j=B j i from sym i j])).trans q
 have col(j:Ix4):∑i:Ix4,B i j*(n i*V j)=a j*(-V j/R):=by
  calc
   _=(∑i:Ix4,B i j*(B⁻¹.mulVec a i))*(-V j/R):=by
    rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;rw [raised];ring
   _=_:=by rw [row]
 change -chartB G z n V=_
 rw [chartB_eval,Finset.sum_comm]
 change -(∑j:Ix4,∑i:Ix4,B i j*(n i*V j))=_
 simp_rw [col]
 have tot:∑j:Ix4,a j*(-V j/R)=-(∑j:Ix4,a j*V j)/R:=by
  calc
   _=(∑j:Ix4,a j*V j)*(-1/R):=by
    rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;ring
   _=_:=by ring
 rw [tot,Fin.sum_univ_succ]
 simp only [a,actualFillingTimeGraphConormal,Fin.cases_zero,Fin.cases_succ,one_mul,neg_mul,Finset.sum_neg_distrib]
 unfold R
 ring

/-- Time and spatial slots of a genuine regular-frame vector. Using one
`Fin.cases` keeps the spatial angular velocity in both the metric contraction
and the derivative of the same height function. -/
def c30rTod6RegularSpacetimeSlots (b:ℝ)(v:SpaceModel):E:=WithLp.toLp 2 (Fin.cases b (fun i=>v i))

/-- Original §7.4: after the weak-reflected graph has supplied its actual
C¹,α bound, strict pressure and bounded height, its conformally rescaled
comparison lapse is O(ρ^α), also at rotational zeros. Any upper bound on
L^(1/3) is measured on the very same chart; the genuine scalar graph
normalization is computed here from its measured pressure. -/
theorem c30rTod6_the_actual_normal_on_the_same_finite_graph_has_a_uniform_physical_comparison_lapse_price_in_its_own_boost_radius
 (G:Cov2)(P:GraphSlopeField)(w:SpaceModel→ℝ)(p a er Z:SpaceModel)
 (κ omega ρ B α H D M ell price p₀:ℝ)(t:ℝ→ℝ)
 (ρp:0≤ρ)(bp:0≤B)(height:|t ρ|≤B)(ep:0<α)(el:α≤1)(hp:0≤H)(dp:0≤D)(mp:0≤M)
 (wp:DifferentiableAt ℝ w a)(trace:(fun s:ℝ=>w (a+s • Z))=ᶠ[𝓝 0] fun _:ℝ=>0)
 (lp:0<ell)(lambda:ell^(1/3:ℝ)≤price)(p0:0<p₀):
 let x:=actualGraphFaceRadialCoordinate κ t ρ
 let z:=actualStationaryGraphWrittenInclusion w p
 let Y:=(κ*w p) • er + omega • Z
 let K:=c30rTod6RegularSpacetimeSlots (κ*x) Y
 (∀i j,G z i j=G z j i)→IsUnit (G z).det→
 (∀i,P z i=fderiv ℝ w p (endUnitAxis i))→p₀≤stationaryGraphPressure G P z→
 x≤1→‖p-a‖=x→|w p|≤M*x→|fderiv ℝ w p er|≤D→‖fderiv ℝ w p-fderiv ℝ w a‖≤H*x^α→
 |ell^(1/3:ℝ)*(-chartB G z (stationaryGraphNormalCoord G P z) K)|≤
 ((price/Real.sqrt p₀)*(|κ| * (1+M*D)+|omega| * H*‖Z‖)*(Real.exp (|κ| * B))^α)*ρ^α:=by
 intro x z Y K sym det same pressure small sameR W dW dHolder
 let L:=fderiv ℝ w p; let e:=ell^(1/3:ℝ);let r:=Real.sqrt (stationaryGraphPressure G P z)
 have ep':0<e:=Real.rpow_pos_of_pos lp _
 have root:0<Real.sqrt p₀:=Real.sqrt_pos.mpr p0
 have rr:Real.sqrt p₀≤r:=Real.sqrt_le_sqrt pressure
 have rp:0<r:=root.trans_le rr
 have budget:|e/r|≤price/Real.sqrt p₀:=by
  rw [abs_of_pos (div_pos ep' rp)];exact div_le_div_of_nonneg_left ep'.le root rr |>.trans (div_le_div_of_nonneg_right lambda root.le)
 have fee:0≤price/Real.sqrt p₀:=(div_pos (ep'.trans_le lambda) root).le
 have splitY:L Y=∑i:Ix3,Y i*L (endUnitAxis i):=by
  calc
   _=L (∑i:Ix3,Y i • endUnitAxis i):=congrArg (fun v:SpaceModel=>L v) (sum_smul_endUnitAxis Y).symm
   _=_:=by simp only [map_sum,map_smul,smul_eq_mul]
 have formula: -chartB G z (stationaryGraphNormalCoord G P z) K=(κ*x-L Y)/r:=by
  rw [c30rTod6_pairing_the_native_graph_normal_with_any_original_stationary_column_recovers_its_own_full_graph_conormal G P z K sym det]
  change (κ*x-∑i:Ix3,P z i*Y i)/r=_
  rw [splitY]
  apply congrArg (fun v:ℝ=>(κ*x-v)/r)
  apply Finset.sum_congr rfl;intro i _;rw [same];exact mul_comm _ _
 have raw:=actualGraph_same_reflected_face_actual_boost_lapse_is_small_at_receding_radius
  w p a er Z κ omega ρ B α H D M (price/Real.sqrt p₀) t ρp bp height ep el hp dp mp fee wp trace (e/r) budget small sameR W dW dHolder
 rw [formula]
 change |e*((κ*x-L Y)/r)|≤_
 change |(e/r)*(κ*x-L Y)|≤_ at raw
 rwa [show e*((κ*x-L Y)/r)=(e/r)*(κ*x-L Y) from by ring]

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_pairing_the_native_graph_normal_with_any_original_stationary_column_recovers_its_own_full_graph_conormal
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_normal_on_the_same_finite_graph_has_a_uniform_physical_comparison_lapse_price_in_its_own_boost_radius
