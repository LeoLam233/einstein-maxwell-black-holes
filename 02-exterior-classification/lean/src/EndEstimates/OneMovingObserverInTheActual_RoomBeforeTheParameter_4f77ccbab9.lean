import C30RTod6EveryRecedingGenuineFiniteMaximalFillingOnThePuncturedHalfCollarConvergesAtOneParameterWithoutAnySuppliedJetCompactnessOrGlobalLimitGraph
namespace EMClassification.C30RSeatEnds
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "J" => ActualGraphFullJet

private theorem tod6_scalar_holders_on_one_local_room_transport_to_a_moving_center_of_the_same_jet_sequence
 (u:ℕ→V→ℝ)(a:ℕ→V)(x:V)(t:ℝ)(U:Set V)(α C:ℝ)(ap:0<α)
 (openRoom:U∈𝓝 x)(conv:Tendsto a atTop (𝓝 x))(atx:Tendsto (fun n=>u n x) atTop (𝓝 t))
 (bound:∀ᶠ n in atTop,ActualGraphLocalScalarHolderBound U α C (u n)):
 Tendsto (fun n=>u n (a n)) atTop (𝓝 t):=by
 have hx:x∈U:=mem_of_mem_nhds openRoom
 have rad:Tendsto (fun n=>‖a n-x‖) atTop (𝓝 0):=tendsto_iff_norm_sub_tendsto_zero.mp conv
 have pow:Tendsto (fun n=>‖a n-x‖^α) atTop (𝓝 0):=by
   have e:ContinuousAt (fun t:ℝ=>t^α) 0:=continuousAt_id.rpow_const (Or.inr ap.le)
   simpa only [Function.comp_def,Real.zero_rpow ap.ne'] using e.tendsto.comp rad
 have lim:Tendsto (fun n=>C*‖a n-x‖^α) atTop (𝓝 0):=by
   simpa only [mul_zero] using ((tendsto_const_nhds (x:=C)).mul pow)
 have err:∀ᶠ n in atTop,|u n (a n)-u n x|≤C*‖a n-x‖^α:=by
   filter_upwards [bound,conv.eventually openRoom] with n B ha
   exact B.2 (a n) ha x hx
 have delta:Tendsto (fun n=>u n (a n)-u n x) atTop (𝓝 0):=by
   rw [tendsto_iff_norm_sub_tendsto_zero]
   simpa only [sub_zero,Real.norm_eq_abs] using squeeze_zero' (.of_forall (fun n=>abs_nonneg (u n (a n)-u n x))) err lim
 simpa only [sub_add_cancel,zero_add] using delta.add atx

private theorem tod6_the_same_physical_annulus_has_four_joint_holder_prices_eventually_at_its_true_limit_event
 (G:ℝ→Cov2)(δ:ℝ)(s:ℕ→ℝ)(u:ℕ→V→ℝ)(A:C30RTod6EventualHeightAndSlopeOnOneTruePuncturedFiniteAnnulus u)
 (B:C30RTod6TheActualPhysicalDataOnOneEventuallyUnmodifiedComparisonAnnulus G δ s u A)
 (d:ℕ→ℕ)(hd:StrictMono d)(c:ℝ)(cp:c∈Icc δ 1)(cs:Tendsto (s ∘ d) atTop (𝓝 c))
 (h:V→ℝ)(hC:ContinuousOn h (ball A.z A.R))
 (uc:∀ε:ℝ,0<ε→∀ᶠ n in atTop,∀x∈ball A.z A.R,|u (d n) x-h x|<ε)
 (p:V)(hp:p∈ball A.z A.R):
 ∃(V₀:Set V)(α C:ℝ),V₀∈𝓝 p ∧ 0<α ∧ ∀ᶠ n in atTop,
  ActualGraphLocalScalarHolderBound V₀ α C (u (d n)) ∧ ∀i:Ix3,ActualGraphLocalScalarHolderBound V₀ α C (chartDirectional (endUnitAxis i) (u (d n))):=by
 classical
 have val(y:V)(hy:y∈ball A.z A.R):Tendsto (fun n=>u (d n) y) atTop (𝓝 (h y)):=by
   apply Metric.tendsto_nhds.mpr
   intro ε ep;filter_upwards [uc ε ep] with n hn;simpa only [Real.dist_eq] using hn y hy
 have maxH:|h p|≤B.H:=by
   apply le_of_tendsto (val p hp).abs
   filter_upwards [hd.tendsto_atTop.eventually (eventually_ge_atTop A.first)] with n hn
   exact B.height _ hn p hp
 obtain ⟨pe,vert⟩:=B.event c cp p hp (h p) maxH
 obtain ⟨r,rp,step⟩:=c30rTod6_the_true_timelike_vertical_finite_reader_and_the_observed_slopes_pay_the_four_local_prices_for_the_actual_maximal_fillings
    G B.U B.openU B.gS B.gN B.gSym B.gLor c (h p) p pe vert B.m A.C B.mp
 have near:ball A.z A.R ∩ h ⁻¹' ball (h p) (r/2)∈𝓝 p:=
   inter_mem (isOpen_ball.mem_nhds hp) ((hC.continuousAt (isOpen_ball.mem_nhds hp)).tendsto.eventually (ball_mem_nhds _ (half_pos rp)))
 obtain ⟨l,lp,inc⟩:=Metric.mem_nhds_iff.mp near
 let l₀:=min l (min r 1)
 have lpos:0<l₀:=lt_min lp (lt_min rp zero_lt_one)
 have ll:l₀≤l:=min_le_left _ _
 have lr:l₀≤r:=(min_le_right _ _).trans (min_le_left _ _)
 have lo:l₀≤1:=(min_le_right _ _).trans (min_le_right _ _)
 let R:=l₀/4
 have Rpos:0<R:=div_pos lpos (by norm_num)
 have R1:R≤1:=by dsimp only [R];linarith only [lo]
 have space:3*R<l₀:=by dsimp only [R];linarith only [lpos]
 have hd₂:ball A.z A.R⊆ball A.z (2*A.R):=ball_subset_ball (by linarith only [A.rp])
 have place:ball p l₀⊆ball A.z A.R:=fun y hy=>(inc (ball_subset_ball ll hy)).1
 have hroom(y:V)(hy:y∈ball p l₀):dist (h y) (h p)<r/2:=(inc (ball_subset_ball ll hy)).2
 have valid:∀ᶠ n in atTop,A.first≤d n ∧ s (d n)∈closedBall c r ∧ ∀y∈ball p l₀,u (d n) y∈closedBall (h p) r:=by
   filter_upwards [hd.tendsto_atTop.eventually (eventually_ge_atTop A.first),cs.eventually (ball_mem_nhds c rp),uc (r/2) (half_pos rp)] with n hn sc un
   refine ⟨hn,ball_subset_closedBall sc,?_⟩
   intro y hy;rw [mem_closedBall]
   have uH:dist (u (d n) y) (h y)<r/2:=by rw [Real.dist_eq];exact un y (place hy)
   linarith only [dist_triangle (u (d n) y) (h y) (h p),uH,hroom y hy]
 obtain ⟨N,ok⟩:=eventually_atTop.mp valid
 let lag:ℕ→ℕ:=fun n=>max N n
 have vv(n:ℕ):A.first≤d (lag n) ∧ s (d (lag n))∈closedBall c r ∧ ∀y∈ball p l₀,u (d (lag n)) y∈closedBall (h p) r:=ok _ (le_max_left _ _)
 obtain ⟨α,C,ap,_,_,hold⟩:=step (s∘d∘lag) (u∘d∘lag) R l₀ Rpos R1 space lr (fun n=>(vv n).2.1)
   (fun n=>(A.uc _ (vv n).1).mono (place.trans hd₂))
   (fun n y hy=>⟨(vv n).2.2 y hy,A.slope _ (vv n).1 y (hd₂ (place hy)),B.price _ (vv n).1 y (place hy)⟩)
   (fun n φ cf sf=>B.weak _ (vv n).1 φ cf (sf.trans place))
 refine ⟨ball p (R/2),α,C,ball_mem_nhds p (half_pos Rpos),ap,?_⟩
 filter_upwards [eventually_ge_atTop N] with n hn
 simpa only [Function.comp_apply,lag,max_eq_right hn] using hold n

/-- Each moving sequence in a compact part of the punctured collar reads
the very same global height and derivative germ, not some separately
picked local limiting slice. The subsequence selecting the angle is taken
only after the global smooth physical graph has been chosen. -/
theorem c30rTod6_a_moving_physical_cut_in_the_same_real_punctured_collar_reads_one_entire_true_maximal_height_and_its_three_original_slopes_after_the_parameter_is_determined
 (G:ℝ→Cov2)(δ:ℝ)(s:ℕ→ℝ)(sp:∀n,s n∈Icc δ 1)(u:ℕ→V→ℝ)
 (A:ℕ→C30RTod6EventualHeightAndSlopeOnOneTruePuncturedFiniteAnnulus u)
 (B:∀k,C30RTod6TheActualPhysicalDataOnOneEventuallyUnmodifiedComparisonAnnulus G δ s u (A k))
 (D:Opens V)(cover:(⋃k:ℕ,ball (A k).z (A k).R)=D):
 ∃(d:ℕ→ℕ)(s₀:ℝ)(w:V→ℝ),StrictMono d ∧ s₀∈Icc δ 1 ∧ Tendsto (fun n=>s (d n)) atTop (𝓝 s₀) ∧
 ContDiffOn ℝ ∞ w D ∧ (∀y∈D,Tendsto (fun n=>actualGraphFullJetDisplay (u (d n)) y) atTop (𝓝 (actualGraphFullJetDisplay w y))) ∧
 (∀y∈D,c30rTod6SameFinitePhysicalMaximalEquation G s₀ w y) ∧
 ∀(K:Set V),IsCompact K→K⊆D→∀(x:ℕ→V),(∀n,x n∈K)→
   ∃(b:ℕ→ℕ)(p:V),StrictMono b ∧ p∈K ∧ Tendsto (fun n=>x (b n)) atTop (𝓝 p) ∧
   Tendsto (fun n=>actualAxisRepack.symm (u (d (b n)) (x (b n)),x (b n))) atTop (𝓝 (actualAxisRepack.symm (w p,p))) ∧
   ∀i:Ix3,Tendsto (fun n=>actualGraphVerticalPhysicalSlope (u (d (b n))) (actualAxisRepack.symm (u (d (b n)) (x (b n)),x (b n))) i) atTop
    (𝓝 (actualGraphVerticalPhysicalSlope w (actualAxisRepack.symm (w p,p)) i)):=by
 classical
 obtain ⟨d,s₀,w,inc,st,tc,smooth,law,jets,uni⟩:=c30rTod6_the_measured_positive_finite_fillings_have_one_smooth_punctured_maximal_graph_and_convergent_physical_first_jet_without_presupposing_a_chamber_or_a_limit_solution G δ s sp u A B D cover
 refine ⟨d,s₀,w,inc,st,tc,smooth,jets,law,?_⟩
 intro K kc inside x xm
 letI : CompactSpace K:=isCompact_iff_compactSpace.mp kc
 let h:ℕ→K:=fun n=>⟨x n,xm n⟩
 obtain ⟨q,b,mono,hb⟩:=CompactSpace.tendsto_subseq h
 let p:=q.1
 have ax:Tendsto (fun n=>x (b n)) atTop (𝓝 p):=continuous_subtype_val.continuousAt.tendsto.comp hb
 have pd:p∈D:=inside q.2
 have co:p∈⋃k:ℕ,ball (A k).z (A k).R:=by rw [cover];exact pd
 obtain ⟨k,hk⟩:=Set.mem_iUnion.mp co
 have sub:ball (A k).z (A k).R⊆D:=by
   intro y hy
   change y∈(D:Set V)
   rw [←cover];exact mem_iUnion.mpr ⟨k,hy⟩
 obtain ⟨V₀,α,C,nbr,ap,holds⟩:=tod6_the_same_physical_annulus_has_four_joint_holder_prices_eventually_at_its_true_limit_event G δ s u (A k) (B k) d inc s₀ st tc w (smooth.continuousOn.mono sub) (uni k) p hk
 let n:=d∘b
 have slots:=mono.tendsto_atTop.eventually holds
 have full:Tendsto (fun j=>actualGraphFullJetDisplay (u (n j)) p) atTop (𝓝 (actualGraphFullJetDisplay w p)):=(jets p pd).comp mono.tendsto_atTop
 have hval:Tendsto (fun j=>u (n j) (x (b j))) atTop (𝓝 (w p)):=
   tod6_scalar_holders_on_one_local_room_transport_to_a_moving_center_of_the_same_jet_sequence
     (fun j=>u (n j)) (fun j=>x (b j)) p (w p) V₀ α C ap nbr ax ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp full) (slots.mono (fun _ h=>h.1))
 refine ⟨b,p,mono,q.2,ax,actualAxisRepack.symm.continuous.continuousAt.tendsto.comp (hval.prodMk_nhds ax),?_⟩
 intro i
 have xy:Tendsto (fun j=>(actualGraphFullJetDisplay (u (n j)) p).2.2) atTop (𝓝 ((actualGraphFullJetDisplay w p).2.2)):= (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp full
 have fixed:Tendsto (fun j=>chartDirectional (endUnitAxis i) (u (n j)) p) atTop (𝓝 (chartDirectional (endUnitAxis i) w p)):=by
   have F:= (PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) i).continuousAt.tendsto.comp xy
   change Tendsto (fun j=>(actualGraphFullJetDisplay (u (n j)) p).2.2 i) atTop (𝓝 ((actualGraphFullJetDisplay w p).2.2 i)) at F
   simpa only [actualGraph_same_regraph_actual_slope_in_Appendix_axis,chartDirectional] using F
 have mov:=tod6_scalar_holders_on_one_local_room_transport_to_a_moving_center_of_the_same_jet_sequence
   (fun j=>chartDirectional (endUnitAxis i) (u (n j))) (fun j=>x (b j)) p _ V₀ α C ap nbr ax fixed (slots.mono (fun _ h=>h.2 i))
 have eq(v:V→ℝ)(q:V):actualGraphVerticalPhysicalSlope v (actualAxisRepack.symm (v q,q)) i=chartDirectional (endUnitAxis i) v q:=by
   unfold actualGraphVerticalPhysicalSlope;rw [actualAxisRepack.apply_symm_apply];exact actualGraph_same_regraph_actual_slope_in_Appendix_axis v q i
 change Tendsto (fun j=>actualGraphVerticalPhysicalSlope (u (n j)) (actualAxisRepack.symm (u (n j) (x (b j)),x (b j))) i) atTop (𝓝 (actualGraphVerticalPhysicalSlope w (actualAxisRepack.symm (w p,p)) i))
 simp only [eq]
 exact mov

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_a_moving_physical_cut_in_the_same_real_punctured_collar_reads_one_entire_true_maximal_height_and_its_three_original_slopes_after_the_parameter_is_determined
