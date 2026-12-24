import C30RSeatEndsTheSameGenuineExtremeSpacetimeEndPaysJointAllWordBoundsAndUniformLinearErrorsForItsOriginalMetricVelocityAndThreeArbitrarilyIndexedPhysicalADMReadingsOnEveryTrueAngularAnnulusR2
import C30RSeatEndsOnTheOneBareCanonicalEndRosterEveryActualTerminalClockZeroEventPaysItsUniqueSmoothOriginalThreePotentialTraceForTheGenuineParameterizedCapsR4

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 Tod3.ChartCovariance Tod3.StationaryPrimitive
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V₃" => (ℝ×(ℝ×ℝ))
local notation "PC" => 𝓘(ℝ,Ω)
private theorem expDepthDies:Tendsto (fun s:ℝ=>Real.exp (-s)) atTop (𝓝 (0:ℝ)):=by
  apply Metric.tendsto_nhds.mpr
  intro δ hp
  filter_upwards [eventually_gt_atTop (-Real.log δ)] with x hx
  rw [Real.dist_eq,sub_zero,abs_of_pos (Real.exp_pos _)]
  exact (Real.exp_lt_exp.mpr (by linarith : -x<Real.log δ)).trans_eq (Real.exp_log hp)

/-- At unit ratio and zero rescaled time the physical event used for the
annular all-word estimate is literally the positive-side time-zero event at
depth s.  Separate canonical potentials cannot be manufactured by choosing
a second periodic continuation. -/
theorem the_original_corotating_three_potential_traces_of_the_uniform_physical_annular_estimates_agree_with_the_registered_zero_time_events_on_the_same_angular_type
 {B C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
 (j:ℝ→ℝ×C→B)(Γ:C→ℝ)(Φ:C×ℝ→C)(inv:∀s y,Γ (Φ (y,s))=Γ y)
 (val:B→V₃)(J₀:ℝ→C→B)(reader:∀s y,J₀ s y=j (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))
 (old model:C→V₃)(trace:∀y,Tendsto (fun s:ℝ=>val (J₀ s y)) atTop (𝓝 (old y)))
 (cost:∀y:C,let e:=chartAt Ω y
   let z:=(WithLp.toLp 2 ![(0:ℝ),1,(e y).1,(e y).2]:E)
   ∃δ>0,∀k:Fin 3,∃L≥0,∀ε∈Ioo (0:ℝ) δ,
   ‖originalSharpADMPotentialSlot k (val (originalChargedScaledCorotatingEvent j y Γ Φ ε z))-originalSharpADMPotentialSlot k (model y)‖≤L*ε):
 model=old:=by
 funext y
 let e:=chartAt Ω y
 let z:=(WithLp.toLp 2 ![(0:ℝ),1,(e y).1,(e y).2]:E)
 obtain ⟨δ,dp,h⟩:=cost y
 have live:y∈e.source:=mem_chart_source Ω y
 have event(s:ℝ):originalChargedScaledCorotatingEvent j y Γ Φ (Real.exp (-s)) z=J₀ s y:=by
   rw [reader]
   dsimp only [originalChargedScaledCorotatingEvent]
   change j (Γ (Φ (e.symm (e y),-Real.log (Real.exp (-s)*1)))*(Real.exp (-s)*1))
    (0/Real.exp (-s)-1/(Real.exp (-s)*1),Φ (e.symm (e y),-Real.log (Real.exp (-s)*1)))=_
   simp only [e.left_inv live,mul_one,Real.log_inv,Real.log_exp,neg_neg,inv,zero_div,zero_sub,one_div,Real.exp_neg,inv_inv]
 have each(k:Fin 3):originalSharpADMPotentialSlot k (model y)=originalSharpADMPotentialSlot k (old y):=by
   let Lk:=originalSharpADMPotentialSlot k
   obtain ⟨L,Lp,bounds⟩:=h k
   have van:Tendsto (fun s:ℝ=>L*Real.exp (-s)) atTop (𝓝 (0:ℝ)):=by simpa only [mul_zero] using (tendsto_const_nhds (x:=L)).mul expDepthDies
   have h1:Tendsto (fun s:ℝ=>Lk (val (J₀ s y))) atTop (𝓝 (Lk (model y))):=by
     apply Metric.tendsto_nhds.mpr
     intro a ap
     filter_upwards [expDepthDies (gt_mem_nhds dp),van (gt_mem_nhds ap)] with t ht hsmall
     have bound:=bounds (Real.exp (-t)) ⟨Real.exp_pos _,ht⟩
     rw [event t] at bound
     exact (show dist (Lk (val (J₀ t y))) (Lk (model y))≤L*Real.exp (-t) from by simpa only [dist_eq_norm] using bound).trans_lt hsmall
   exact tendsto_nhds_unique h1 (Lk.continuous.continuousAt.tendsto.comp (trace y))
 exact Prod.ext (each 0) (Prod.ext (each 1) (each 2))

/-- Only the genuine zero-word specializations at a singleton inside each
true Gaussian launch ball are needed for the uniqueness.  The exact same
bounds are present in the measured metric/velocity/potential joint price. -/
theorem a_single_genuine_native_annulus_in_each_existing_launch_chart_forces_the_literal_extreme_ADM_trace_in_every_slot_of_its_full_field_book
 {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (Γ:C→ℝ)(Φ:C×ℝ→C)(inv:∀s y,Γ (Φ (y,s))=Γ y)
 (val:M→V₃)(J₀:ℝ→C→M)(reader:∀s y,J₀ s y=j (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))
 (old model:C→V₃)(trace:∀y,Tendsto (fun s:ℝ=>val (J₀ s y)) atTop (𝓝 (old y)))
 (cost:∀(i:C)(K:Set (ℝ×Ω)),IsCompact K→K⊆Ioi (0:ℝ)×ˢMetric.ball (chartAt Ω i i) (A i).d→
   let π:E→L[ℝ]ℝ×Ω:=(axisRead 1).prod chargedGaussianAngleProjection
   let X:=originalChargedScaledCorotatingEvent j i Γ Φ
   ∃δ>0,∃O:Set E,∀k:Fin 3,OriginalPhysicalSharpJetOnRoom (π ⁻¹' K) O δ
    (fun ε z=>originalSharpADMPotentialSlot k (val (X ε z)))
    (fun z=>originalSharpADMPotentialSlot k (model ((chartAt Ω i).symm (chargedGaussianAngleProjection z))))):
 model=old:=by
 apply the_original_corotating_three_potential_traces_of_the_uniform_physical_annular_estimates_agree_with_the_registered_zero_time_events_on_the_same_angular_type j Γ Φ inv val J₀ reader old model trace
 intro y e z
 let K:Set (ℝ×Ω):={(1,e y)}
 have foot:K⊆Ioi (0:ℝ)×ˢMetric.ball (e y) (A y).d:=by
   rw [Set.singleton_subset_iff]
   exact ⟨(show (0:ℝ)<1 by norm_num),Metric.mem_ball_self (A y).positive.2⟩
 obtain ⟨δ,dp,O,tensor⟩:=cost y K isCompact_singleton foot
 refine ⟨δ,dp,?_⟩
 intro k
 obtain ⟨B,Bp,L,Lp,bound⟩:=(tensor k).2.2 []
 refine ⟨L,Lp,?_⟩
 intro ε ep
 let π:E→L[ℝ]ℝ×Ω:=(axisRead 1).prod chargedGaussianAngleProjection
 have loc:z∈π ⁻¹' K:=by change ((1:ℝ),e y)∈({((1:ℝ),e y)}:Set (ℝ×Ω));exact Set.mem_singleton _
 have est:‖originalSharpADMPotentialSlot k (val (originalChargedScaledCorotatingEvent j y Γ Φ ε z))-
   originalSharpADMPotentialSlot k (model (e.symm (e y)))‖≤L*ε:=(bound ⟨ε,ep⟩ z loc).2.2
 simpa only [e.left_inv (mem_chart_source Ω y)] using est

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_single_genuine_native_annulus_in_each_existing_launch_chart_forces_the_literal_extreme_ADM_trace_in_every_slot_of_its_full_field_book
