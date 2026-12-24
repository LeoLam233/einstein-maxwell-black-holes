import C30RSeatEndsTheGenuineNonlinearADMInterpolationOfTheActualTerminalModelsHasOneSmoothFirstJetAndRetainsExactlyItsOwnPhysicalDiagonalR4
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

namespace EMClassification.C30RSeatEnds
open Set Function Filter Metric Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

private theorem compact_first_jet_price {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (O K:Set E) (oo:IsOpen O) (kc:IsCompact K) (ko:K⊆O) (J:E→F) (c:ContDiffOn ℝ 1 J O):
    ∃r>0,∃B≥0,∀u∈K,∀v:E,dist v u≤r→v∈O ∧ ‖J v-J u‖≤B*dist v u:=by
  obtain ⟨r,rp,room⟩:=kc.exists_cthickening_subset_open oo ko
  let T:=cthickening r K
  have tc:IsCompact T:=kc.cthickening
  have cd:=c.continuousOn_fderiv_of_isOpen oo (by norm_num)
  obtain ⟨M,bd⟩:=tc.exists_bound_of_continuousOn (cd.mono room)
  refine ⟨r,rp,max 0 M,le_max_left _ _,?_⟩
  intro u uk v vu
  have cb:closedBall u r⊆T:=fun z hz=>mem_cthickening_of_dist_le z u r K uk hz
  have hv:v∈closedBall u r:=vu
  have hu:u∈closedBall u r:=mem_closedBall_self rp.le
  have df(z:E)(hz:z∈closedBall u r):DifferentiableAt ℝ J z:=
    (c.contDiffAt (oo.mem_nhds (room (cb hz)))).differentiableAt (by norm_num)
  have wd(z:E)(hz:z∈closedBall u r):‖fderiv ℝ J z‖≤max 0 M:=(bd z (cb hz)).trans (le_max_right _ _)
  refine ⟨room (cb hv),?_⟩
  simpa only [dist_eq_norm] using (convex_closedBall u r).norm_image_sub_le_of_norm_fderiv_le df wd hu hv

def actualCutInterpolationJet (G M:Cov2) (χ:SpaceTimeModel→ℝ) (z:SpaceTimeModel):ActualNativeSwitchJet:=
  ((G z,M z,χ z), fun i=>(fderiv ℝ G z (eAxis i),fderiv ℝ M z (eAxis i),fderiv ℝ χ z (eAxis i)))

def actualPhysicalFullMetricJet (G:Cov2) (z:SpaceTimeModel):ActualNativeMetricJet:=(G z,fun i=>fderiv ℝ G z (eAxis i))

private theorem writeInterpolation (G M:Cov2) (χ:SpaceTimeModel→ℝ) (z:SpaceTimeModel)
    (g:DifferentiableAt ℝ G z)(m:DifferentiableAt ℝ M z)(c:DifferentiableAt ℝ χ z)
    (inside:(G z,M z,χ z)∈genuineTemporalTerminalSwitchRoom):
    actualPhysicalFullMetricJet (fun y=>c30rTod5GenuineNativeTemporalCutoff (G y) (M y) (χ y)) z
      =genuineTemporalTerminalSwitchFirstJet (actualCutInterpolationJet G M χ z):=by
  let P:=fun y=>(G y,M y,χ y)
  let T:SpaceTimeModel→L[ℝ] ActualNativeSwitchArg:=(fderiv ℝ G z).prod ((fderiv ℝ M z).prod (fderiv ℝ χ z))
  have pt:HasFDerivAt P T z:=g.hasFDerivAt.prodMk (m.hasFDerivAt.prodMk c.hasFDerivAt)
  obtain ⟨_,oo,cc,_⟩:=the_same_nonlinear_physical_ADM_rim_switch_and_its_actual_first_jet_are_smooth_on_their_own_open_temporal_Lorentz_room
  have ct:HasFDerivAt genuineTemporalTerminalSwitch (fderiv ℝ genuineTemporalTerminalSwitch (P z)) (P z):=
    ((cc.contDiffAt (oo.mem_nhds inside)).differentiableAt (by simp)).hasFDerivAt
  have eq:fderiv ℝ (genuineTemporalTerminalSwitch∘P) z=(fderiv ℝ genuineTemporalTerminalSwitch (P z)).comp T:=(ct.comp z pt).fderiv
  apply Prod.ext
  · rfl
  · funext i
    change fderiv ℝ (genuineTemporalTerminalSwitch∘P) z (eAxis i)=_
    rw [eq];rfl

/-- In the scaled coordinates, the model jet includes the actual cutoff and its
four bounded derivatives. Neither errors nor derivatives of these cutoff weights
are multiplied by a second unscaled inverse radius. This uses the installed
nonlinear ADM rule, not a convex sum of spacetime metrics. -/
theorem the_actual_installed_ADM_rim_switch_keeps_the_same_uniform_first_jet_error_in_its_real_ratio_coordinates
    (K:Set ActualNativeSwitchJet)(kc:IsCompact K)(ko:K⊆genuineTemporalTerminalSwitchRoom ×ˢ univ):
    ∃r>0,∃B≥0,∀(G M:Cov2)(χ:SpaceTimeModel→ℝ)(z:SpaceTimeModel)(C ε:ℝ),
      DifferentiableAt ℝ G z → DifferentiableAt ℝ M z → DifferentiableAt ℝ χ z →
      actualCutInterpolationJet M M χ z∈K →
      ((fun x=>c30rTod5GenuineNativeTemporalCutoff (M x) (M x) (χ x))=ᶠ[𝓝 z] M) →
      C*ε≤r → ‖G z-M z‖≤C*ε →
      (∀i:Ix4,‖fderiv ℝ G z (eAxis i)-fderiv ℝ M z (eAxis i)‖≤C*ε) →
      ‖actualPhysicalFullMetricJet (fun x=>c30rTod5GenuineNativeTemporalCutoff (G x) (M x) (χ x)) z-
        actualPhysicalFullMetricJet M z‖≤(B*C)*ε:=by
  letI:FiniteDimensional ℝ ActualNativeSwitchJet:=by unfold ActualNativeSwitchJet ActualNativeSwitchArg;infer_instance
  letI:ProperSpace ActualNativeSwitchJet:=FiniteDimensional.proper ℝ _
  obtain ⟨_,oo,_,js⟩:=the_same_nonlinear_physical_ADM_rim_switch_and_its_actual_first_jet_are_smooth_on_their_own_open_temporal_Lorentz_room
  obtain ⟨r,rp,B,b0,price⟩:=compact_first_jet_price _ K (oo.prod isOpen_univ) kc ko genuineTemporalTerminalSwitchFirstJet (js.of_le (by simp))
  refine ⟨r,rp,B,b0,?_⟩
  intro G M χ z C ε Gd Md χd mk germ re zer one
  let m:=actualCutInterpolationJet M M χ z
  let g:=actualCutInterpolationJet G M χ z
  have ep:0≤C*ε:=(norm_nonneg _).trans zer
  have d:dist g m≤C*ε:=by
    rw [dist_eq_norm]
    change max (max ‖G z-M z‖ ‖((M z,χ z)-(M z,χ z))‖)
      ‖(fun i:Ix4=>(fderiv ℝ G z (eAxis i),fderiv ℝ M z (eAxis i),fderiv ℝ χ z (eAxis i)))-
        (fun i:Ix4=>(fderiv ℝ M z (eAxis i),fderiv ℝ M z (eAxis i),fderiv ℝ χ z (eAxis i)))‖≤_
    simp only [sub_self,norm_zero,max_le_iff]
    refine ⟨⟨zer,ep⟩,(pi_norm_le_iff_of_nonneg ep).mpr ?_⟩
    intro i
    change max ‖fderiv ℝ G z (eAxis i)-fderiv ℝ M z (eAxis i)‖
      ‖((fderiv ℝ M z (eAxis i),fderiv ℝ χ z (eAxis i))-(fderiv ℝ M z (eAxis i),fderiv ℝ χ z (eAxis i)))‖≤_
    simp only [sub_self,norm_zero,max_le_iff];exact ⟨one i,ep⟩
  obtain ⟨og,pr⟩:=price m mk g (d.trans re)
  have diag:actualPhysicalFullMetricJet (fun x=>c30rTod5GenuineNativeTemporalCutoff (M x) (M x) (χ x)) z=actualPhysicalFullMetricJet M z:=by
    apply Prod.ext
    · exact germ.self_of_nhds
    · funext i
      exact congrArg (fun L:SpaceTimeModel→L[ℝ]Matrix Ix4 Ix4 ℝ=>L (eAxis i)) germ.fderiv_eq
  rw [←diag,writeInterpolation G M χ z Gd Md χd og.1,writeInterpolation M M χ z Md Md χd (ko mk).1]
  exact pr.trans ((mul_le_mul_of_nonneg_left d b0).trans_eq (by ring))

#print axioms the_actual_installed_ADM_rim_switch_keeps_the_same_uniform_first_jet_error_in_its_real_ratio_coordinates
end
end EMClassification.C30RSeatEnds
