import TOD4_GRAPH_ACTUAL_OUTER_NONCIRCULAR_TRUE_DRIFT_R2
import Mathlib.Analysis.Normed.Operator.Basic

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "Z" => ActualGraphFullJet

def c30rTod5SameStationaryMetricSlopeFlux {X:Type*}
    (B:V→X)(F:Ix3→X×V→ℝ)(i:Ix3)(z:Z):ℝ:=
  F i (B z.1,z.2.2)

def c30rTod5SameStationaryMetricSlopeDifferential {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
    (B:V→X)(x:V):Z→L[ℝ](X×V):=
  ((fderiv ℝ B x).comp (ContinuousLinearMap.fst ℝ V (ℝ×V))).prod
    ((ContinuousLinearMap.snd ℝ ℝ V).comp (ContinuousLinearMap.snd ℝ V (ℝ×V)))

theorem c30rTod5_the_true_native_stationary_full_jet_moves_only_by_its_own_metric_and_slope_differential
    {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
    (B:V→X)(F:Ix3→X×V→ℝ)(i:Ix3)(z:Z)(v:Z)
    (Bd:DifferentiableAt ℝ B z.1)(Fd:DifferentiableAt ℝ (F i) (B z.1,z.2.2)):
    fderiv ℝ (c30rTod5SameStationaryMetricSlopeFlux B F i) z v=
      fderiv ℝ (F i) (B z.1,z.2.2) (fderiv ℝ B z.1 v.1,v.2.2):=by
  let E:Z→L[ℝ]V:=ContinuousLinearMap.fst ℝ V (ℝ×V)
  let S:Z→L[ℝ]V:=(ContinuousLinearMap.snd ℝ ℝ V).comp (ContinuousLinearMap.snd ℝ V (ℝ×V))
  have C:HasFDerivAt (fun a:Z=>(B a.1,a.2.2)) (c30rTod5SameStationaryMetricSlopeDifferential B z.1) z:=
    (Bd.hasFDerivAt.comp z E.hasFDerivAt).prodMk S.hasFDerivAt
  rw [show c30rTod5SameStationaryMetricSlopeFlux B F i=F i∘fun a:Z=>(B a.1,a.2.2) from rfl,
    (Fd.hasFDerivAt.comp z C).fderiv]
  rfl

theorem c30rTod5_the_true_native_stationary_full_jet_derivative_is_bounded_by_its_actual_metric_and_slope_lipschitz_prices
    {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
    (B:V→X)(F:Ix3→X×V→ℝ)(i:Ix3)(z:Z)
    (Bd:DifferentiableAt ℝ B z.1)(Fd:DifferentiableAt ℝ (F i) (B z.1,z.2.2))
    (M K:ℝ)(M0:0≤M)(K0:0≤K)
    (P:‖fderiv ℝ (F i) (B z.1,z.2.2)‖≤M)(D:‖fderiv ℝ B z.1‖≤K):
    ‖fderiv ℝ (c30rTod5SameStationaryMetricSlopeFlux B F i) z‖≤M*(K+1):=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [c30rTod5_the_true_native_stationary_full_jet_moves_only_by_its_own_metric_and_slope_differential B F i z v Bd Fd]
  have a:‖v.1‖≤‖v‖:=le_max_left _ _
  have b:‖v.2.2‖≤‖v‖:=(le_max_right _ _).trans (le_max_right _ _)
  have c:‖fderiv ℝ B z.1 v.1‖≤K*‖v‖:=
    ((fderiv ℝ B z.1).le_opNorm _).trans (mul_le_mul D a (norm_nonneg _) K0)
  have w:‖(fderiv ℝ B z.1 v.1,v.2.2)‖≤(K+1)*‖v‖:=by
    change max ‖fderiv ℝ B z.1 v.1‖ ‖v.2.2‖≤_
    exact max_le (c.trans (by nlinarith only [norm_nonneg v]))
      (b.trans (by nlinarith only [mul_nonneg K0 (norm_nonneg v)]))
  exact ((fderiv ℝ (F i) (B z.1,z.2.2)).le_opNorm _).trans
    ((mul_le_mul P w (norm_nonneg _) M0).trans_eq (by ring))

theorem c30rTod5_the_same_full_stationary_cartesian_flux_is_smooth_on_its_true_composed_open_domain
    {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
    (B:V→X)(F:Ix3→X×V→ℝ)(U:Set V)(Uo:IsOpen U)
    (O:Set (X×V))(Oo:IsOpen O)(BS:ContDiffOn ℝ ∞ B U)
    (FS:∀i,ContDiffOn ℝ ∞ (F i) O):
    let W:Set Z:={z|z.1∈U ∧ (B z.1,z.2.2)∈O}
    IsOpen W ∧ ∀i,ContDiffOn ℝ ∞ (c30rTod5SameStationaryMetricSlopeFlux B F i) W:=by
  intro W
  let V₀:Set Z:=Prod.fst⁻¹' U
  let b:=fun z:Z=>(B z.1,z.2.2)
  have Vop:IsOpen V₀:=Uo.preimage continuous_fst
  have Bc:ContDiffOn ℝ ∞ b V₀:=
    (BS.comp contDiff_fst.contDiffOn (fun z hz=>hz)).prodMk (contDiff_snd.comp contDiff_snd).contDiffOn
  have Wo:IsOpen W:=isOpen_iff_mem_nhds.mpr (fun z Hz=>by
    have c:ContinuousAt b z:=(Bc.contDiffAt (Vop.mem_nhds Hz.1)).continuousAt
    filter_upwards [Vop.eventually_mem Hz.1,c.eventually (Oo.mem_nhds Hz.2)] with w W₀ W₁
    exact ⟨W₀,W₁⟩)
  exact ⟨Wo,fun i=>(FS i).comp (Bc.mono (fun z hz=>hz.1)) (fun z hz=>hz.2)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_native_stationary_full_jet_moves_only_by_its_own_metric_and_slope_differential
#print axioms EMClassification.Tod4.c30rTod5_the_true_native_stationary_full_jet_derivative_is_bounded_by_its_actual_metric_and_slope_lipschitz_prices
#print axioms EMClassification.Tod4.c30rTod5_the_same_full_stationary_cartesian_flux_is_smooth_on_its_true_composed_open_domain
