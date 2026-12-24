import C30RTod5TheSameCompactPhysicalMatrixAndSlopeBookBoundsTheActualInducedSpatialGramOfEveryOneOfItsLegitimateChordsR2
import C30RTod5TheActualExtremeMetricOpensItsOwnFullJetCurrentAndLowerSourceRoomAtEveryRealPositiveBufferedEventR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "M4" => Matrix Ix4 Ix4 ℝ
local notation "J" => ActualGraphFullJet

def c30rTod5MeasuredPhysicalPressureChamber (G:Cov2)(K:Set E)(R m:ℝ):Set J:=
  {q|actualGraphNativeFullJetEvent q∈K ∧ ‖q.2.2‖≤R ∧
    m≤actualGraphNativeFullJetPressure G q}

set_option maxHeartbeats 1100000 in
/-- The actual finite-dimensional metric-time data of every retained
extreme chart give the *same* constants for both true physical
nonstationary fields and their slope ellipticity on each genuine
chord chamber. In particular, no independent ellipticity or
differentiability of the family in its index is an input. -/
theorem c30rTod5_the_real_extreme_metric_family_supplies_all_of_its_own_actual_uniform_indexed_coefficient_prices_on_its_true_buffered_chambers
    {I:Type*}(F:Set I)(G:I→Cov2)(W K:Set E)(Wo:IsOpen W)(KW:K⊆W)
    (B R d m:ℝ)(B0:0≤B)(dp:0<d)(mp:0<m)
    (gs:∀a∈F,ContDiffOn ℝ ∞ (G a) W)
    (pay:∀a∈F,∀z∈K,‖G a z‖≤B ∧ ‖(G a z)⁻¹‖≤B ∧ (G a z).det≤ -d ∧
      ‖fderiv ℝ (G a) z‖≤B ∧ ‖c30rTod5PhysicalOriginalTimeMatrix (G a) z‖≤B ∧
      ‖fderiv ℝ (c30rTod5PhysicalOriginalTimeMatrix (G a)) z‖≤B)
    (lor:∀a∈F,∀z∈K,(G a z).transpose=G a z ∧
      ∃L:E≃L[ℝ]E,∀x y,actualFillingPair4 (G a z) x y=graphMinkowskiPair (L x) (L y)):
    ∃C≥0,∃ell>0,∀a∈F,
      let Kₐ:=c30rTod5MeasuredPhysicalPressureChamber (G a) K R m;
      let P:=actualGraphVerticalFrozenJetFlux (G a);
      let H:=actualGraphVerticalOriginalLowerSource (G a);
      (∀i:Ix4,ContinuousOn (fderiv ℝ (P i)) Kₐ) ∧ ContinuousOn (fderiv ℝ H) Kₐ ∧
      ∀q∈Kₐ,
        (∀i:Ix4,DifferentiableAt ℝ (P i) q ∧ ‖fderiv ℝ (P i) q‖≤C) ∧
        DifferentiableAt ℝ H q ∧ ‖fderiv ℝ H q‖≤C ∧
        ∀v:V,ell*‖v‖^2≤∑i:Ix3,(∑j:Ix3,fderiv ℝ (P i.succ) q (0,0,endUnitAxis j)*v j)*v i:=by
  obtain ⟨S,Sc,Sr,M,Mp,Mprice,enter⟩:=
    c30rTod5_one_actual_determinant_inverse_and_conormal_price_puts_every_true_written_metric_and_slope_in_one_compact_regular_chamber
      (max B R) d m dp mp
  obtain ⟨Bₕ,Bₕ0,hs⟩:=
    c30rTod5_the_whole_same_physical_matrix_conormal_book_bounds_its_own_induced_spatial_matrix_of_each_actual_tilt S Sc
  obtain ⟨Af,Af0,fprice⟩:=
    c30rTod5_the_true_universal_physical_current_owns_one_two_jet_price_on_each_compact_matrix_conormal_chamber S Sc Sr
  obtain ⟨Ah,Ah0,hprice⟩:=
    c30rTod5_the_original_height_source_has_a_uniform_first_derivative_price_on_one_compact_matrix_time_jet_and_conormal_book
      S Sc Sr (Metric.closedBall (0:M4) B) (isCompact_closedBall _ _)
  obtain ⟨ell,ellp,ellip⟩:=
    c30rTod5_the_genuine_tilted_normal_flux_owns_one_uniform_elliptic_symbol_from_its_same_four_metric_pressure_and_spatial_slot_price
      Bₕ d m M dp mp Mp
  let L:=c30rTod5FullPhysicalEventCLM
  let Q:=c30rTod5FullPhysicalSlopeCLM
  let R₀:=B*‖L‖+‖Q‖
  have Rn:0≤R₀:=add_nonneg (mul_nonneg B0 (norm_nonneg _)) (norm_nonneg _)
  let C:=Af*R₀+Ah*(R₀+B*‖L‖)
  have C0:0≤C:=add_nonneg (mul_nonneg Af0 Rn) (mul_nonneg Ah0 (add_nonneg Rn (mul_nonneg B0 (norm_nonneg _))))
  refine ⟨C,C0,ell,ellp,?_⟩
  intro a ha Kₐ P H
  let O:=c30rTod5OriginalPositivePhysicalFullJetRoom (G a) W
  let Z:=c30rTod5PhysicalStateOfTheOldFullJet (G a)
  let Y:=c30rTod5PhysicalStateOfItsActualTimeJet (G a)
  let Vg:=c30rTod5PhysicalOriginalTimeMatrix (G a)
  obtain ⟨o,pS,hS⟩:=c30rTod5_the_actual_extreme_nonstationary_metric_pays_its_real_open_positive_jet_room_and_both_original_equation_fields_are_smooth_there
     (G a) W Wo (gs a ha)
  have into(q:J)(hq:q∈Kₐ):Z q∈S:=by
    have zm:=pay a ha (L q) hq.1
    exact enter (G a (L q)) q.2.2 (zm.1.trans (le_max_left _ _)) (zm.2.1.trans (le_max_left _ _))
      (hq.2.1.trans (le_max_right _ _)) zm.2.2.1 hq.2.2
  have ko:Kₐ⊆O:=fun q hq=>⟨KW hq.1,Sr (into q hq)⟩
  have vgS:ContDiffOn ℝ ∞ Vg W:=
    (((gs a ha).fderiv_of_isOpen Wo (m:=∞) (by simp)).clm_apply contDiffOn_const)
  refine ⟨fun i=>((pS i).fderiv_of_isOpen o (m:=∞) (by simp)).continuousOn.mono ko,
    (hS.fderiv_of_isOpen o (m:=∞) (by simp)).continuousOn.mono ko,?_⟩
  intro q qK
  have zK:L q∈K:=qK.1
  have zW:L q∈W:=KW zK
  have zD:DifferentiableAt ℝ (G a) (L q):=((gs a ha).contDiffAt (Wo.mem_nhds zW)).differentiableAt (by simp)
  have tD:DifferentiableAt ℝ Vg (L q):=(vgS.contDiffAt (Wo.mem_nhds zW)).differentiableAt (by simp)
  have zS:=into q qK
  have gp:=pay a ha (L q) zK
  have ys:Y q∈S×ˢMetric.closedBall (0:M4) B:=⟨zS,by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact gp.2.2.2.2.1⟩
  have near:∀ᶠ y in 𝓝 q,DifferentiableAt ℝ (G a) (L y) ∧ Z y∈c30rTod5PhysicalSlopeCurrentRoom:=
    (o.eventually_mem (ko qK)).mono (fun y hy=>⟨
      ((gs a ha).contDiffAt (Wo.mem_nhds hy.1)).differentiableAt (by simp),hy.2⟩)
  have fp(i:Ix4):DifferentiableAt ℝ (P i) q ∧ ‖fderiv ℝ (P i) q‖≤Af*R₀:=by
    have m':‖fderiv ℝ (c30rTod5OwnMatrixConormalCurrent i) (Z q)‖≤Af:=by
      simpa only [norm_iteratedFDeriv_one] using fprice i 1 (by norm_num) (Z q) zS
    exact c30rTod5_the_real_positive_old_flux_has_its_original_operator_price_from_the_same_differentiated_physical_state
      (G a) q i Af B Af0 B0 zD tD gp.2.2.2.1 gp.2.2.2.2.2 (Sr zS) m'
  have hp:DifferentiableAt ℝ H q ∧ ‖fderiv ℝ H q‖≤Ah*(R₀+B*‖L‖):=
    c30rTod5_the_genuine_old_time_source_has_its_exact_local_physical_operator_price_from_the_same_differentiated_matrix_time_jet
      (G a) q Ah B Ah0 B0 zD tD gp.2.2.2.1 gp.2.2.2.2.2 (Sr zS) near (hprice _ ys)
  refine ⟨fun i=>⟨(fp i).1,(fp i).2.trans (le_add_of_nonneg_right (mul_nonneg Ah0 (add_nonneg Rn (mul_nonneg B0 (norm_nonneg _)))))⟩,
    hp.1,hp.2.trans (le_add_of_nonneg_left (mul_nonneg Af0 Rn)),?_⟩
  obtain ⟨sym,frame⟩:=lor a ha (L q) zK
  exact ellip (G a) q.1 q.2.1 q.2.2 gp.2.2.1 sym qK.2.2 (Mprice (Z q) zS)
    (hs (Z q) zS) (fun i=>(fp i.succ).1) frame

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_real_extreme_metric_family_supplies_all_of_its_own_actual_uniform_indexed_coefficient_prices_on_its_true_buffered_chambers
