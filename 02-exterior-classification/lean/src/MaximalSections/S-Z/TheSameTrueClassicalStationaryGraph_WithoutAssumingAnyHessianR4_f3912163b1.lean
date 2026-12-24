import C30RTod5TheTrueFullStationaryJetFluxReadsTheSameMatrixDifferentialAndTheSameSlopeColumnsWithoutAnyHeightTermR2
import TOD4_GRAPH_ACTUAL_INDEXED_TRUE_PRESSURE_COMMON_NATIVE_FIRST_JET
import TOD4_GRAPH_APPENDIX_ACTUAL_LINEARIZED_LOCAL_REGULAR
import integration_tod3.RestActualExteriorDivergenceTest

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "Jet" => ActualGraphFullJet

/-- The measurable difference quotients come from the same classical
geometric stationary equation. Exact compact integration by parts
and the existing smooth-test-to-Lipschitz passage are used on the
real buffered ball. No Hessian price is charged to the graph. -/
theorem c30rTod5_a_family_of_the_same_true_stationary_cartesian_pressure_equations_controls_their_first_Holder_jets_from_only_one_convex_slope_chamber
    {I X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
    (u:I→V→ℝ)(B:I→V→X)(Φ:Ix3→X×V→ℝ)(O K:Set (X×V))
    (Oo:IsOpen O)(KO:K⊆O)(FS:∀i,ContDiffOn ℝ ∞ (Φ i) O)
    (J:NNReal)(lip:∀a,LipschitzWith J (u a))
    (k M D ℓ:ℝ)(M0:0≤M)(D0:0≤D)(ell0:0<ℓ)
    (US:∀a,ContDiffOn ℝ ∞ (u a) (ball (0:V) 4))
    (BS:∀a,ContDiffOn ℝ ∞ (B a) (ball (0:V) 4))
    (BD:∀a x,x∈ball (0:V) 4→‖fderiv ℝ (B a) x‖≤D)
    (sl:∀a x,x∈ball (0:V) 4→‖actualGraphSpatialLiftSlope (u a) x‖≤k)
    (room:∀a x p,x∈ball (0:V) 4→‖p‖≤k→(B a x,p)∈K)
    (Fb:∀i z,z∈K→‖fderiv ℝ (Φ i) z‖≤M)
    (E:∀a x p,x∈ball (0:V) 4→‖p‖≤k→∀v:V,
      ℓ*‖v‖^2≤∑i:Ix3,(∑j:Ix3,fderiv ℝ (Φ i) (B a x,p) (0,endUnitAxis j)*v j)*v i)
    (pde:∀a x,x∈ball (0:V) 4→
      (∑i:Ix3,graphDir (endUnitAxis i) (fun y=>Φ i (B a y,actualGraphSpatialLiftSlope (u a) y)) x)=0):
    ∃α C:ℝ,0<α ∧ α<1 ∧ 0≤C ∧
      ∀a i,ActualGraphLocalScalarHolderBound (ball (0:V) (1/2)) α C
        (graphDir (endUnitAxis i) (u a)):=by
  let U:=ball (0:V) 4
  let L:=fun a=>c30rTod5SameStationaryMetricSlopeFlux (B a) Φ
  let G:=fun (_:I) (_:Jet)=>(0:ℝ)
  let C:Set Jet:=closedBall (0:V) 3 ×ˢ ((univ:Set ℝ) ×ˢ closedBall (0:V) k)
  let W (a:I):Set Jet:={z|z.1∈U ∧ (B a z.1,z.2.2)∈O}
  have Uo:IsOpen U:=isOpen_ball
  have Kv:Convex ℝ C:=
    (convex_closedBall (0:V) 3).prod ((convex_univ:Convex ℝ (univ:Set ℝ)).prod (convex_closedBall (0:V) k))
  have A (a:I):IsOpen (W a) ∧ ∀i,ContDiffOn ℝ ∞ (L a i) (W a):=
    c30rTod5_the_same_full_stationary_cartesian_flux_is_smooth_on_its_true_composed_open_domain
      (B a) Φ U Uo O Oo (BS a) FS
  have inU(z:Jet)(hz:z∈C):z.1∈U:=closedBall_subset_ball (by norm_num:(3:ℝ)<4) hz.1
  have pB(z:Jet)(hz:z∈C):‖z.2.2‖≤k:=by
    simpa only [mem_closedBall,dist_zero_right] using hz.2.2
  have CW(a:I):C⊆W a:=fun z hz=>⟨inU z hz,KO (room a z.1 z.2.2 (inU z hz) (pB z hz))⟩
  have db(a:I)(z:Jet)(hz:z∈C):DifferentiableAt ℝ (B a) z.1:=
    ((BS a).contDiffAt (Uo.mem_nhds (inU z hz))).differentiableAt (by simp)
  have df(a:I)(i:Ix3)(z:Jet)(hz:z∈C):
      DifferentiableAt ℝ (Φ i) (B a z.1,z.2.2):=
    ((FS i).contDiffAt (Oo.mem_nhds (CW a hz).2)).differentiableAt (by simp)
  have Fprice(a:I)(i:Ix3)(z:Jet)(hz:z∈C):‖fderiv ℝ (L a i) z‖≤M*(D+1):=
    c30rTod5_the_true_native_stationary_full_jet_derivative_is_bounded_by_its_actual_metric_and_slope_lipschitz_prices
      (B a) Φ i z (db a z hz) (df a i z hz) M D M0 D0
      (Fb i _ (room a z.1 z.2.2 (inU z hz) (pB z hz))) (BD a z.1 (inU z hz))
  have ell(a:I)(z:Jet)(hz:z∈C)(v:V):
      ℓ*‖v‖^2≤∑i:Ix3,(∑j:Ix3,fderiv ℝ (L a i) z (0,0,endUnitAxis j)*v j)*v i:=by
    have row(i j:Ix3):fderiv ℝ (L a i) z (0,0,endUnitAxis j)=
        fderiv ℝ (Φ i) (B a z.1,z.2.2) (0,endUnitAxis j):=by
      unfold L
      rw [c30rTod5_the_true_native_stationary_full_jet_moves_only_by_its_own_metric_and_slope_differential
        (B a) Φ i z (0,0,endUnitAxis j) (db a z hz) (df a i z hz)]
      simp only [map_zero]
    simpa only [row] using E a z.1 z.2.2 (inU z hz) (pB z hz) v
  have e1(i:Ix3):‖endUnitAxis i‖=1:=by
    rw [endUnitAxis_basis]
    exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one i
  have seg(a:I)(i:Ix3)(h:ℝ)(_hp:0 < |h|)(hh:|h| < 1):
    ∀ᵐ x ∂(volume:Measure V),x∈closedBall (0:V) (2*1)→
      ∀t∈Icc (0:ℝ) 1,actualGraphOriginalChord (u a) (endUnitAxis i) h x t∈C:=by
    apply Eventually.of_forall
    intro x hx t ht
    have xp:‖x‖≤2:=by simpa only [mem_closedBall,dist_zero_right,mul_one] using hx
    let y:=x+h • endUnitAxis i
    have yp:‖y‖≤3:=by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,e1,mul_one]
      linarith only [xp,hh]
    have xx:x∈closedBall (0:V) 3:=by
      rw [mem_closedBall,dist_zero_right];linarith only [xp]
    have yy:y∈closedBall (0:V) 3:=by simpa only [mem_closedBall,dist_zero_right] using yp
    have jet(z:V)(zz:z∈closedBall (0:V) 3):actualGraphFullJetDisplay (u a) z∈C:=by
      refine ⟨zz,trivial,?_⟩
      change dist (actualGraphSpatialLiftSlope (u a) z) 0≤k
      rw [dist_zero_right]
      exact sl a z (closedBall_subset_ball (by norm_num:(3:ℝ)<4) zz)
    unfold actualGraphOriginalChord
    exact Kv (jet x xx) (jet y yy) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let Q(a:I)(i:Ix3)(x:V):ℝ:=L a i (actualGraphFullJetDisplay (u a) x)
  have QS(a:I)(i:Ix3):ContDiffOn ℝ ∞ (Q a i) U:=
    ((A a).2 i).comp
      (actualGraph_full_jet_local_regular U Uo (u a) ∞ (by simpa using US a))
      (fun x xu=>⟨xu,KO (room a x _ xu (sl a x xu))⟩)
  have dlt:(7/2:ℝ)<4:=by norm_num
  have hF(a:I)(i:Ix3):IntegrableOn (Q a i) (closedBall (0:V) (7/2)) volume:=
    ((QS a i).continuousOn.mono (closedBall_subset_ball dlt)).integrableOn_compact (isCompact_closedBall _ _)
  have hG(a:I):IntegrableOn (fun x=>G a (actualGraphFullJetDisplay (u a) x))
      (closedBall (0:V) (7/2)) volume:=by
    change IntegrableOn (fun _:V=>(0:ℝ)) _ _
    exact integrable_zero _ _ _
  have weak(a:I)(χ:V→ℝ)(χs:ContDiff ℝ ∞ χ)(χp:tsupport χ⊆ball (0:V) (7/2)):
      (∫x,stationaryGraphWeakIntegrand (fun x i=>Q a i x)
        (fun x=>G a (actualGraphFullJetDisplay (u a) x)) χ x)=0:=by
    have Kχ:HasCompactSupport χ:=
      (isCompact_closedBall (0:V) (7/2)).of_isClosed_subset (isClosed_tsupport χ)
        (χp.trans ball_subset_closedBall)
    have flux:=rest_actual_exterior_divergence_free_compact_test U Uo (Q a) χ
      (χs.of_le (by simp)) Kχ (χp.trans (ball_subset_ball dlt.le))
      (fun x X i=>(((QS a i).of_le (by simp)).contDiffAt (Uo.mem_nhds X)))
      (fun x X=>by
        simpa only [Q,L,c30rTod5SameStationaryMetricSlopeFlux,actualGraphFullJetDisplay,
          actualGraphSpatialLiftSlope,normCutSpatialPartial,graphDir] using pde a x X)
    simpa only [stationaryGraphWeakIntegrand,G,mul_zero,zero_mul,add_zero,normCutSpatialPartial,mul_comm] using flux
  have dG(a:I):fderiv ℝ (G a)=(fun _:Jet=>(0:Jet→L[ℝ]ℝ)):=by
    funext z
    exact (hasFDerivAt_const (c:=(0:ℝ)) z).fderiv
  apply actualGraph_indexed_true_pressure_produces_common_native_first_holder_jet L G u J lip 0 1
    (7/2) ℓ (M*(D+1)) (by norm_num) le_rfl (by norm_num) ell0 (by positivity) (fun _=>C)
  · exact fun a i z Zc=>(((A a).2 i).contDiffAt ((A a).1.mem_nhds (CW a Zc))).differentiableAt (by simp)
  · exact fun a i=>(((A a).2 i).continuousOn_fderiv_of_isOpen (A a).1 (by simp)).mono (CW a)
  · intro a z Zc
    exact differentiableAt_const (c:=(0:ℝ))
  · intro a
    rw [dG a]
    exact continuousOn_const
  · exact Fprice
  · intro a z Zc
    rw [dG a]
    change ‖(0:Jet→L[ℝ]ℝ)‖≤M*(D+1)
    rw [norm_zero]
    positivity
  · exact ell
  · exact seg
  · exact hF
  · exact hG
  · exact weak

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_family_of_the_same_true_stationary_cartesian_pressure_equations_controls_their_first_Holder_jets_from_only_one_convex_slope_chamber
