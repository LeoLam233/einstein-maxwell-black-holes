import C30RSeatEndsTheMetricJetOfTheActualNonlinearInnerSwitchFeedsBothLogPowerBarriersWithTheirTruePressureAndTrueMeanCurvatureOnEverySufficientlyLateRatioBandR4
namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Tod4
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

/-- The signed barrier amplitude, not its fractional power as a function of the
cut rate at zero, is the compact parameter. Only spacetime derivatives of the
actual graph and metric enter. No bounded spacetime time interval is needed. -/
theorem every_genuine_stationary_model_slot_and_the_two_actual_graph_slope_jets_range_in_one_compact_admissible_chamber_over_the_same_physical_ratio_and_angle_body
 {P X:Type*}[NormedAddCommGroup P][NormedSpace ℝ P][NormedAddCommGroup X][NormedSpace ℝ X]
 (K:Set (P×X))(kc:IsCompact K)(π:E→L[ℝ]X)(slot:P×X→C30RTod5BarrierSlot)
 (smooth:∀v∈K,ContDiffAt ℝ ∞ slot v)(paid:∀v∈K,slot v∈c30rTod5BarrierSlotDomain):
 ∃J:Set C30RTod5BarrierFirstJet,IsCompact J ∧ J⊆c30rTod5BarrierFirstJetDomain ∧
 ∀(p:P)(z:E),(p,π z)∈K→∀(G:Cov2)(q:GraphSlopeField),
 (fun w:E=>(G w,q w))=ᶠ[𝓝 z](fun w=>slot (p,π w))→c30rTod5NativeBarrierFirstJetOf G q z∈J:=by
 let L:E→L[ℝ]P×X:=(0:E→L[ℝ]P).prod π
 let A:=fun v:P×X=>(slot v,fun i:Ix4=>fderiv ℝ slot v (L (eAxis i)))
 have ac:ContinuousOn A K:=by
   intro x hx
   have df:ContinuousAt (fderiv ℝ slot) x:=(smooth x hx).continuousAt_fderiv (by simp)
   exact ((smooth x hx).continuousAt.prodMk (continuousAt_pi.mpr fun i=>df.clm_apply continuousAt_const)).continuousWithinAt
 refine ⟨A '' K,kc.image_of_continuousOn ac,?_,?_⟩
 · rintro val ⟨w,hw,rfl⟩;exact ⟨paid w hw,mem_univ _⟩
 · intro p z hz G q germ
   have lin:HasFDerivAt (fun w:E=>(p,π w)) L z:=(hasFDerivAt_const p z).prodMk π.hasFDerivAt
   have df:fderiv ℝ (fun w:E=>(G w,q w)) z=(fderiv ℝ slot (p,π z)).comp L:=
     germ.fderiv_eq.trans (((smooth _ hz).differentiableAt (by simp)).hasFDerivAt.comp z lin).fderiv
   refine ⟨(p,π z),hz,?_⟩
   unfold A c30rTod5NativeBarrierFirstJetOf
   refine Prod.ext ?_ ?_
   · exact germ.self_of_nhds.symm
   · change (fun i:Ix4=>(fderiv ℝ slot (p,π z)) (L (eAxis i))) = (fun i:Ix4=>fderiv ℝ (fun x:E=>(G x,q x)) z (eAxis i))
     rw [df];rfl
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_genuine_stationary_model_slot_and_the_two_actual_graph_slope_jets_range_in_one_compact_admissible_chamber_over_the_same_physical_ratio_and_angle_body
