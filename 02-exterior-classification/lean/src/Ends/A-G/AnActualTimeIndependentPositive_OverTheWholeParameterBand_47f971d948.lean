import C30RSeatEndsTheInstalledPhysicalADMLapseGramAndShiftSwitchKeepsTheWholeUniformLinearFirstJetErrorOfTheSameMetricOnItsActualRatioAnnulusR2
namespace EMClassification.C30RSeatEnds
open Set Function Filter Metric Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "B" => (ℝ×(ℝ×ℝ))
local notation "Z" => (ℝ×B)
local notation "Mat" => (Matrix Ix4 Ix4 ℝ)

/-- Compactness is only imposed on the original ratio/launch labels.  All
of spacetime time is retained, since both the stationary model and the
actual cutoff factor through the same spatial projection.  The resulting
compact set is a set of complete input jets, not just matrix values. -/
theorem the_parameter_dependent_physical_model_and_its_own_stationary_ratio_cutoff_supply_one_compact_safe_set_of_all_fully_written_diagonal_switch_jets
 (K:Set B)(kc:IsCompact K)(π:E→L[ℝ]B)(F:Z→Mat)(χ:B→ℝ)
 (h:∀s∈Icc (0:ℝ) 1,∀x∈K,ContDiffAt ℝ ∞ F (s,x) ∧ (F (s,x)).det<0 ∧ ((F (s,x))⁻¹) 0 0<0)
 (c:∀x∈K,ContDiffAt ℝ ∞ χ x):
 ∃J:Set ActualNativeSwitchJet,IsCompact J ∧ J⊆genuineTemporalTerminalSwitchRoom ×ˢ univ ∧
 ∀s∈Icc (0:ℝ) 1,∀z:E,π z∈K→∀(M:Cov2)(χ₀:E→ℝ),
 M=ᶠ[𝓝 z](fun w=>F (s,π w)) → χ₀=ᶠ[𝓝 z](fun w=>χ (π w)) → actualCutInterpolationJet M M χ₀ z∈J:=by
 classical
 let L:E→L[ℝ]Z:=(0:E→L[ℝ]ℝ).prod π
 let A:Z→ActualNativeSwitchJet:=fun q=>((F q,F q,χ q.2),fun k=>(fderiv ℝ F q (L (eAxis k)),fderiv ℝ F q (L (eAxis k)),fderiv ℝ χ q.2 (π (eAxis k))))
 let S:Set Z:=Icc (0:ℝ) 1 ×ˢ K
 have cont:ContinuousOn A S:=by
   intro q hq
   obtain ⟨s,x⟩:=q
   have hF:= (h s hq.1 x hq.2).1
   have fx:ContinuousAt F (s,x):=hF.continuousAt
   have cx:ContinuousAt (fun q:Z=>χ q.2) (s,x):=(c x hq.2).continuousAt.comp continuous_snd.continuousAt
   have dF:ContinuousAt (fderiv ℝ F) (s,x):=hF.continuousAt_fderiv (by simp)
   have dc:ContinuousAt (fun q:Z=>fderiv ℝ χ q.2) (s,x):=((c x hq.2).continuousAt_fderiv (by simp)).comp continuous_snd.continuousAt
   have cols(k:Ix4):ContinuousAt (fun q:Z=>(fderiv ℝ F q (L (eAxis k)),fderiv ℝ F q (L (eAxis k)),fderiv ℝ χ q.2 (π (eAxis k)))) (s,x):=
     (dF.clm_apply continuousAt_const).prodMk ((dF.clm_apply continuousAt_const).prodMk (dc.clm_apply continuousAt_const))
   exact ((fx.prodMk (fx.prodMk cx)).prodMk (continuousAt_pi.mpr cols)).continuousWithinAt
 refine ⟨A '' S,(isCompact_Icc.prod kc).image_of_continuousOn cont,?_,?_⟩
 · rintro _ ⟨⟨s,x⟩,hx,rfl⟩
   have f:F (s,x)∈genuineTemporalTerminalMatrixRoom:=(h s hx.1 x hx.2).2
   exact ⟨⟨f,f,mem_univ _⟩,mem_univ _⟩
 · intro s hs z hz M χ₀ ge ce
   refine ⟨(s,π z),⟨hs,hz⟩,?_⟩
   have lin:HasFDerivAt (fun w:E=>(s,π w)) L z:=(hasFDerivAt_const s z).prodMk π.hasFDerivAt
   have df:fderiv ℝ M z=(fderiv ℝ F (s,π z)).comp L:=ge.fderiv_eq.trans (((h s hs (π z) hz).1.differentiableAt (by simp)).hasFDerivAt.comp z lin).fderiv
   have dc:fderiv ℝ χ₀ z=(fderiv ℝ χ (π z)).comp π:=ce.fderiv_eq.trans (((c (π z) hz).differentiableAt (by simp)).hasFDerivAt.comp z π.hasFDerivAt).fderiv
   unfold A actualCutInterpolationJet
   rw [ge.self_of_nhds,ce.self_of_nhds,df,dc]
   rfl
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_parameter_dependent_physical_model_and_its_own_stationary_ratio_cutoff_supply_one_compact_safe_set_of_all_fully_written_diagonal_switch_jets
