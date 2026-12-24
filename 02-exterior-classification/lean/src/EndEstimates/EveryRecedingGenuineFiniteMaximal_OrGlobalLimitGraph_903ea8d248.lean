import C30RTod6AllRecedingPositiveFiniteHeightsAndTheirPhysicalParameterHaveOneLocallyUniformLimitBeforeAnyParameterDependentConvexJetRoomsAreChosen
import C30RTod6TheLocalPhysicalParameterWindowAtTheObservedLimitEventProducesTheActualSmoothMaximalHeightBeforeAnyCommonJetChamberAcrossDifferentRadii

namespace EMClassification.C30RSeatEnds
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace ClassificationInput Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "J" => ActualGraphFullJet

/-- Data on the true buffered Rindler annulus of one fixed physical size,
as delivered by height barriers, the observed central angle, and the
actual maximal equation. Neither K nor any prior limiting graph occurs. -/
structure C30RTod6TheActualPhysicalDataOnOneEventuallyUnmodifiedComparisonAnnulus
 (G:ℝ→Cov2)(δ:ℝ)(s:ℕ→ℝ)(u:ℕ→V→ℝ)
 (A:C30RTod6EventualHeightAndSlopeOnOneTruePuncturedFiniteAnnulus u) where
 U:Set (ℝ×E)
 openU:IsOpen U
 gS:∀i j,ContDiffOn ℝ ∞ (fun q:ℝ×E=>G q.1 q.2 i j) U
 gN:∀q∈U,(G q.1 q.2).det<0
 gSym:∀q∈U,(G q.1 q.2).transpose=G q.1 q.2
 gLor:∀q∈U,∃L:E≃L[ℝ]E,∀v w,actualFillingPair4 (G q.1 q.2) v w=graphMinkowskiPair (L v) (L w)
 H:ℝ
 height:∀n≥A.first,∀y∈ball A.z A.R,|u n y|≤H
 event:∀a∈Icc δ 1,∀y∈ball A.z A.R,∀t:ℝ,|t|≤H→(a,actualAxisRepack.symm (t,y))∈U ∧ G a (actualAxisRepack.symm (t,y)) 0 0<0
 m:ℝ
 mp:0<m
 price:∀n≥A.first,∀y∈ball A.z A.R,m≤actualGraphNativeFullJetPressure (G (s n)) (actualGraphFullJetDisplay (u n) y)
 weak:∀n≥A.first,∀φ:V→ℝ,ContDiff ℝ ∞ φ→tsupport φ⊆ball A.z A.R→
   (∫y,stationaryGraphWeakIntegrand
     (fun y i=>actualGraphVerticalFrozenJetFlux (G (s n)) i.succ (actualGraphFullJetDisplay (u n) y))
     (fun y=>actualGraphVerticalOriginalLowerSource (G (s n)) (actualGraphFullJetDisplay (u n) y)) φ y)=0

private theorem tod6_the_same_height_convergence_in_a_physical_annulus_upgrades_its_own_local_germ_and_all_fixed_point_first_jets
 (G:ℝ→Cov2)(δ:ℝ)(s:ℕ→ℝ)(u:ℕ→V→ℝ)(A:C30RTod6EventualHeightAndSlopeOnOneTruePuncturedFiniteAnnulus u)
 (B:C30RTod6TheActualPhysicalDataOnOneEventuallyUnmodifiedComparisonAnnulus G δ s u A)
 (d:ℕ→ℕ)(hd:StrictMono d)(c:ℝ)(cp:c∈Icc δ 1)(cs:Tendsto (s ∘ d) atTop (𝓝 c))
 (h:V→ℝ)(hC:ContinuousOn h (ball A.z A.R))
 (uc:∀ε:ℝ,0<ε→∀ᶠ n in atTop,∀x∈ball A.z A.R,|u (d n) x-h x|<ε)
 (p:V)(hp:p∈ball A.z A.R):
 ContDiffAt ℝ ∞ h p ∧ c30rTod6SameFinitePhysicalMaximalEquation G c h p ∧
 Tendsto (fun n=>actualGraphFullJetDisplay (u (d n)) p) atTop (𝓝 (actualGraphFullJetDisplay h p)):=by
 classical
 have val(y:V)(hy:y∈ball A.z A.R):Tendsto (fun n=>u (d n) y) atTop (𝓝 (h y)):=by
   apply Metric.tendsto_nhds.mpr
   intro ε ep;filter_upwards [uc ε ep] with n hn;simpa only [Real.dist_eq] using hn y hy
 have maxH:|h p|≤B.H:=by
   apply le_of_tendsto (val p hp).abs
   filter_upwards [hd.tendsto_atTop.eventually (eventually_ge_atTop A.first)] with n hn
   exact B.height _ hn p hp
 obtain ⟨pe,vert⟩:=B.event c cp p hp (h p) maxH
 obtain ⟨r,rp,step⟩:=c30rTod6_the_original_measured_limit_height_on_any_true_receding_positive_box_is_smooth_and_maximal_at_the_same_physical_parameter_and_real_first_jet
    G B.U B.openU B.gS B.gN B.gSym B.gLor c h p pe vert B.m A.C B.mp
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
 have inside:interior (closedBall p (R/4))∈𝓝 p:=interior_mem_nhds.mpr (closedBall_mem_nhds _ (div_pos Rpos (by norm_num)))
 have pcore:p∈interior (closedBall p (R/4)):=mem_of_mem_nhds inside
 have pick(j:ℕ→ℕ)(hj:Tendsto j atTop atTop): ContDiffAt ℝ ∞ h p ∧ c30rTod6SameFinitePhysicalMaximalEquation G c h p ∧
    ∃b:ℕ→ℕ,Tendsto (fun n=>actualGraphFullJetDisplay (u (d (j (b n)))) p) atTop (𝓝 (actualGraphFullJetDisplay h p)):=by
   obtain ⟨N,ok⟩:=eventually_atTop.mp (hj.eventually valid)
   let tail:ℕ→ℕ:=fun n=>N+n
   have ti:StrictMono tail:=fun i j h=>Nat.add_lt_add_left h N
   let a:ℕ→ℕ:=j∘tail
   have ac:Tendsto a atTop atTop:=hj.comp ti.tendsto_atTop
   have good(n:ℕ):A.first≤d (a n) ∧ s (d (a n))∈closedBall c r ∧ ∀y∈ball p l₀,u (d (a n)) y∈closedBall (h p) r:=ok (tail n) (Nat.le_add_right N n)
   have smooth(n:ℕ):ContDiffOn ℝ 1 (u (d (a n))) (ball p l₀):=(A.uc _ (good n).1).mono (place.trans hd₂)
   have bound(n:ℕ)(y:V)(hy:y∈ball p l₀):u (d (a n)) y∈closedBall (h p) r ∧
     ‖(actualGraphFullJetDisplay (u (d (a n))) y).2.2‖≤A.C ∧ B.m≤actualGraphNativeFullJetPressure (G (s (d (a n)))) (actualGraphFullJetDisplay (u (d (a n))) y):=
     ⟨(good n).2.2 y hy,A.slope _ (good n).1 y (hd₂ (place hy)),B.price _ (good n).1 y (place hy)⟩
   obtain ⟨sm,law,b,hb,jets⟩:=step (s∘d∘a) (u∘d∘a) R l₀ Rpos R1 space lr (cs.comp ac) (fun n=>(good n).2.1) smooth
     (fun y hy=>(val y (place hy)).comp ac) bound (fun n φ cf sf=>B.weak _ (good n).1 φ cf (sf.trans place))
   exact ⟨sm.contDiffAt inside,law p pcore,tail∘b,jets p pcore⟩
 have base:=pick id tendsto_id
 exact ⟨base.1,base.2.1,tendsto_of_subseq_tendsto (fun j hj=>(pick j hj).2.2)⟩

/-- The only compactness hypotheses here are the physical estimates
on eventually unmodified subannuli: time/height, three slopes, positive
pressure, the genuine weak equation, and causal geometry. The many
different admissible slope chambers, their centers, a common parameter,
and the limiting smooth PDE solution are all consequences. -/
theorem c30rTod6_the_measured_positive_finite_fillings_have_one_smooth_punctured_maximal_graph_and_convergent_physical_first_jet_without_presupposing_a_chamber_or_a_limit_solution
 (G:ℝ→Cov2)(δ:ℝ)(s:ℕ→ℝ)(sp:∀n,s n∈Icc δ 1)(u:ℕ→V→ℝ)
 (A:ℕ→C30RTod6EventualHeightAndSlopeOnOneTruePuncturedFiniteAnnulus u)
 (B:∀k,C30RTod6TheActualPhysicalDataOnOneEventuallyUnmodifiedComparisonAnnulus G δ s u (A k))
 (D:Opens V)(cover:(⋃k:ℕ,ball (A k).z (A k).R)=D):
 ∃(d:ℕ→ℕ)(c:ℝ)(h:V→ℝ),StrictMono d ∧ c∈Icc δ 1 ∧ Tendsto (s∘d) atTop (𝓝 c) ∧ ContDiffOn ℝ ∞ h D ∧
 (∀y∈D,c30rTod6SameFinitePhysicalMaximalEquation G c h y) ∧
 (∀y∈D,Tendsto (fun n=>actualGraphFullJetDisplay (u (d n)) y) atTop (𝓝 (actualGraphFullJetDisplay h y))) ∧
 ∀k (ε:ℝ),0<ε→∀ᶠ n in atTop,∀x∈ball (A k).z (A k).R,|u (d n) x-h x|<ε:=by
 obtain ⟨d,c,h,hd,cp,cs,hC,lip,uni⟩:=c30rTod6_before_choosing_any_convex_slope_chamber_the_same_receding_finite_fillings_have_one_physical_parameter_and_one_locally_uniform_punctured_height s δ sp u A D cover
 have result(y:V)(hy:y∈D): ContDiffAt ℝ ∞ h y ∧ c30rTod6SameFinitePhysicalMaximalEquation G c h y ∧
   Tendsto (fun n=>actualGraphFullJetDisplay (u (d n)) y) atTop (𝓝 (actualGraphFullJetDisplay h y)):=by
   have index : y∈⋃k:ℕ,ball (A k).z (A k).R:=by rw [cover];exact hy
   obtain ⟨k,hk⟩:=Set.mem_iUnion.mp index
   exact tod6_the_same_height_convergence_in_a_physical_annulus_upgrades_its_own_local_germ_and_all_fixed_point_first_jets G δ s u (A k) (B k) d hd c cp cs h (lip k).continuousOn (uni k) y hk
 exact ⟨d,c,h,hd,cp,cs,fun y hy=>(result y hy).1.contDiffWithinAt,fun y hy=>(result y hy).2.1,fun y hy=>(result y hy).2.2,uni⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_measured_positive_finite_fillings_have_one_smooth_punctured_maximal_graph_and_convergent_physical_first_jet_without_presupposing_a_chamber_or_a_limit_solution
