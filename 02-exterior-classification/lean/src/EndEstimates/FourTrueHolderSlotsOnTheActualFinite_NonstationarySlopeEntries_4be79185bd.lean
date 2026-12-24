import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_FOUR_TILTED_SLOTS_PRODUCE_ONE_ACTUAL_C1_HEIGHT_WITH_CONVERGENT_FULL_PHYSICAL_JETS_R2

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric TopologicalSpace Tod4 Tod3.SpinWeak Tod3.ChartCovariance
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

private theorem tod6_a_common_Holder_bound_reads_a_true_scalar_at_converging_points_of_its_own_graphs
 (S:Set SpaceModel)(α C:ℝ)(hp:0<α)(x:ℕ→SpaceModel)(x₀:SpaceModel)
 (xs:∀n,x n∈S)(xh:x₀∈S)(xt:Tendsto x atTop (𝓝 x₀))
 (u:ℕ→SpaceModel→ℝ)(v:ℝ)(uC:∀n,ActualGraphLocalScalarHolderBound S α C (u n))
 (fixed:Tendsto (fun n=>u n x₀) atTop (𝓝 v)):
 Tendsto (fun n=>u n (x n)) atTop (𝓝 v):=by
 have radius:Tendsto (fun n=>‖x n-x₀‖) atTop (𝓝 0):=tendsto_iff_norm_sub_tendsto_zero.mp xt
 have pow:Tendsto (fun n=>‖x n-x₀‖^α) atTop (𝓝 0):=by
   have cc:ContinuousAt (fun t:ℝ=>t^α) 0:=continuousAt_id.rpow_const (Or.inr hp.le)
   simpa only [Function.comp_def,Real.zero_rpow hp.ne'] using cc.tendsto.comp radius
 have bound:Tendsto (fun n=>C*‖x n-x₀‖^α) atTop (𝓝 0):=by
   simpa only [mul_zero] using ((tendsto_const_nhds (x:=C)).mul pow)
 have diff:Tendsto (fun n=>u n (x n)-u n x₀) atTop (𝓝 0):=by
   rw [tendsto_iff_norm_sub_tendsto_zero]
   simpa only [sub_zero,Real.norm_eq_abs] using
    (squeeze_zero' (Eventually.of_forall (fun n=>abs_nonneg (u n (x n)-u n x₀)))
     (Eventually.of_forall (fun n=>(uC n).2 (x n) (xs n) x₀ xh)) bound)
 simpa only [sub_add_cancel,zero_add] using diff.add fixed

/-- The sphere is chosen before the exhaustion.  On any one of its compact
angular charts, the first component is the *same parameter* and the three
slope entries are evaluated at the *same moving material point*.  The true
spacetime graph location and all first slopes come from four uniform
Hölder slots of the given graph family, not from a prescribed limiting
normal or lapse.  The smaller compact lies in the open core, so the limit
slots are actual derivatives there. -/
theorem c30rTod6_one_sequence_of_true_finite_fixed_radius_samples_has_a_common_convergent_parameter_regular_graph_event_and_all_three_actual_slopes_from_just_four_Holder_slots
 (S T:Set SpaceModel)(Sc:IsCompact S)(Tc:IsCompact T)(TS:T⊆interior S)
 (O:Opens SpaceModel)(SO:S⊆O)(δ α C:ℝ)(ap:0<α)(cp:0≤C)
 (s:ℕ→ℝ)(sp:∀n,s n∈Icc δ 1)(x:ℕ→SpaceModel)(xp:∀n,x n∈T)
 (u:ℕ→SpaceModel→ℝ)(uC:∀n,ContDiffOn ℝ 1 (u n) O)
 (hu:∀n,ActualGraphLocalScalarHolderBound S α C (u n))
 (du:∀n i,ActualGraphLocalScalarHolderBound S α C (chartDirectional (endUnitAxis i) (u n))):
 ∃(r:ℕ→ℕ)(s₀:ℝ)(x₀:SpaceModel)(w:SpaceModel→ℝ),StrictMono r ∧ s₀∈Icc δ 1 ∧ x₀∈T ∧
 ContDiffOn ℝ 1 w (interior S) ∧ Tendsto (fun n=>s (r n)) atTop (𝓝 s₀) ∧
 Tendsto (fun n=>x (r n)) atTop (𝓝 x₀) ∧
 Tendsto (fun n=>actualAxisRepack.symm (u (r n) (x (r n)),x (r n))) atTop (𝓝 (actualAxisRepack.symm (w x₀,x₀))) ∧
 (∀i,Tendsto (fun n=>actualGraphVerticalPhysicalSlope (u (r n)) (actualAxisRepack.symm (u (r n) (x (r n)),x (r n))) i) atTop
 (𝓝 (actualGraphVerticalPhysicalSlope w (actualAxisRepack.symm (w x₀,x₀)) i))) ∧
 ∀y∈interior S,Tendsto (fun n=>actualGraphFullJetDisplay (u (r n)) y) atTop (𝓝 (actualGraphFullJetDisplay w y)):=by
 classical
 obtain ⟨σ,w,sm,wC,full⟩:=actualGraph_same_tilted_four_slots_give_one_actual_C1_height_and_true_moving_jet_convergence
   S Sc O SO α C ap cp u uC hu du
 let D:Set (ℝ×SpaceModel):=Icc δ 1 ×ˢ T
 have K:IsCompact D:=isCompact_Icc.prod Tc
 letI :CompactSpace D:=isCompact_iff_compactSpace.mp K
 let seq:ℕ→D:=fun n=>⟨(s (σ n),x (σ n)),sp _,xp _⟩
 obtain ⟨q,b,bm,bc⟩:=CompactSpace.tendsto_subseq seq
 let r:=σ ∘ b
 have mr:StrictMono r:=sm.comp bm
 have both:Tendsto (fun n=>(s (r n),x (r n))) atTop (𝓝 q.val):=continuous_subtype_val.continuousAt.tendsto.comp bc
 let x₀:=q.val.2
 have xm:x₀∈interior S:=TS q.property.2
 have xIn:x₀∈S:=interior_subset xm
 have yn(n:ℕ):x (r n)∈S:=interior_subset (TS (xp _))
 have yf:Tendsto (fun n=>s (r n)) atTop (𝓝 q.val.1):=continuous_fst.continuousAt.tendsto.comp both
 have xf:Tendsto (fun n=>x (r n)) atTop (𝓝 x₀):=continuous_snd.continuousAt.tendsto.comp both
 have fixed(y:SpaceModel)(hy:y∈interior S):Tendsto (fun n=>actualGraphFullJetDisplay (u (r n)) y) atTop (𝓝 (actualGraphFullJetDisplay w y)):=(full y hy).comp bm.tendsto_atTop
 have value:Tendsto (fun n=>u (r n) (x (r n))) atTop (𝓝 (w x₀)):=
   tod6_a_common_Holder_bound_reads_a_true_scalar_at_converging_points_of_its_own_graphs S α C ap _ x₀ yn xIn xf _ (w x₀) (fun n=>hu _) ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp (fixed x₀ xm))
 have slot(i:Ix3):Tendsto (fun n=>chartDirectional (endUnitAxis i) (u (r n)) (x (r n))) atTop (𝓝 (chartDirectional (endUnitAxis i) w x₀)):=by
   have grd:Tendsto (fun n=>(actualGraphFullJetDisplay (u (r n)) x₀).2.2) atTop (𝓝 (actualGraphFullJetDisplay w x₀).2.2):=(continuous_snd.comp continuous_snd).continuousAt.tendsto.comp (fixed x₀ xm)
   have vi:Tendsto (fun n=>(actualGraphFullJetDisplay (u (r n)) x₀).2.2 i) atTop (𝓝 ((actualGraphFullJetDisplay w x₀).2.2 i)):=
     (PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) i).continuousAt.tendsto.comp grd
   have read:Tendsto (fun n=>chartDirectional (endUnitAxis i) (u (r n)) x₀) atTop (𝓝 (chartDirectional (endUnitAxis i) w x₀)):=by
     simpa only [actualGraph_same_regraph_actual_slope_in_Appendix_axis,chartDirectional] using vi
   exact tod6_a_common_Holder_bound_reads_a_true_scalar_at_converging_points_of_its_own_graphs S α C ap _ x₀ yn xIn xf _ _ (fun n=>du _ i) read
 refine ⟨r,q.val.1,x₀,w,mr,q.property.1,q.property.2,wC,yf,xf,actualAxisRepack.symm.continuous.continuousAt.tendsto.comp (value.prodMk_nhds xf),?_,fixed⟩
 intro i
 have eq(v:SpaceModel→ℝ)(z:SpaceModel):actualGraphVerticalPhysicalSlope v (actualAxisRepack.symm (v z,z)) i=chartDirectional (endUnitAxis i) v z:=by
   unfold actualGraphVerticalPhysicalSlope
   rw [actualAxisRepack.apply_symm_apply]
   exact actualGraph_same_regraph_actual_slope_in_Appendix_axis v z i
 simpa only [eq] using slot i

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_one_sequence_of_true_finite_fixed_radius_samples_has_a_common_convergent_parameter_regular_graph_event_and_all_three_actual_slopes_from_just_four_Holder_slots
