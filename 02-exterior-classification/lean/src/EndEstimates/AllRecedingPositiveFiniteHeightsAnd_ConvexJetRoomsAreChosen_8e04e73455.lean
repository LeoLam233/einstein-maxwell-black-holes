import C30RTod6TheRecedingPositiveFiniteFillingsHaveOneActualSmoothMaximalGraphOnThePuncturedCollarAndOneCommonParameterAtAllItsAnnuli
import TOD4_GRAPH_ACTUAL_SAME_HOLDER_JET_ASCOLI_R2

namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric TopologicalSpace Tod4
open scoped Topology BoundedContinuousFunction ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel

/-- Only actual heights and measured norm of their own three spatial
slopes are requested here. The larger annulus is eventually unmodified;
the entry index and constants depend on its actual physical radius. -/
structure C30RTod6EventualHeightAndSlopeOnOneTruePuncturedFiniteAnnulus (u:ℕ→V→ℝ) where
 z:V
 R:ℝ
 rp:0<R
 first:ℕ
 C:NNReal
 uc:∀n≥first,ContDiffOn ℝ 1 (u n) (ball z (2*R))
 height:∀n≥first,∀x∈closedBall z R, |u n x|≤C
 slope:∀n≥first,∀x∈ball z (2*R),‖(actualGraphFullJetDisplay (u n) x).2.2‖≤C

private theorem tod6_height_slope_in_a_receding_buffer_pays_lipschitz_on_the_same_compact_box
 {u:ℕ→V→ℝ}(A:C30RTod6EventualHeightAndSlopeOnOneTruePuncturedFiniteAnnulus u)(n:ℕ)(hn:A.first≤n):
 LipschitzOnWith A.C (u n) (closedBall A.z A.R):=by
 have dif(x:V)(hx:x∈ball A.z (2*A.R)):DifferentiableAt ℝ (u n) x:=
   ((A.uc n hn).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
 have bd(x:V)(hx:x∈ball A.z (2*A.R)):‖fderiv ℝ (u n) x‖≤A.C:=by
   have h:=A.slope n hn x hx;change ‖horizonWrittenDualVector (fderiv ℝ (u n) x)‖≤A.C at h
   rwa [horizon_written_dual_vector_norm] at h
 exact ((convex_ball A.z (2*A.R)).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℝ) dif bd).mono (closedBall_subset_ball (by linarith only [A.rp]))

/-- Extract the height and the physical s *before* choosing any parameter-
or observer-dependent local ellipticity chamber. Locally uniform convergence
on the original exhausting boxes allows these later chambers to be centered
at (s*,h(x),x) without prescribing any limiting graph or any full jet. -/
theorem c30rTod6_before_choosing_any_convex_slope_chamber_the_same_receding_finite_fillings_have_one_physical_parameter_and_one_locally_uniform_punctured_height
 (s:ℕ→ℝ)(δ:ℝ)(sp:∀n,s n∈Icc δ 1)(u:ℕ→V→ℝ)
 (A:ℕ→C30RTod6EventualHeightAndSlopeOnOneTruePuncturedFiniteAnnulus u)
 (D:Opens V)(cover:(⋃k:ℕ,ball (A k).z (A k).R)=D):
 ∃(d:ℕ→ℕ)(c:ℝ)(h:V→ℝ),StrictMono d ∧ c∈Icc δ 1 ∧ Tendsto (fun n=>s (d n)) atTop (𝓝 c) ∧
 ContinuousOn h D ∧ (∀k,LipschitzOnWith (A k).C h (ball (A k).z (A k).R)) ∧
 ∀k (ε:ℝ),0<ε→∀ᶠ n in atTop,∀x∈ball (A k).z (A k).R,|u (d n) x-h x|<ε:=by
 classical
 let K:=fun k=>closedBall (A k).z (A k).R
 letI :∀k:ℕ,CompactSpace (K k):= fun k=>isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
 let lag(k n:ℕ):ℕ:=max (A k).first n
 have lip(k n:ℕ):LipschitzOnWith (A k).C (u (lag k n)) (K k):=
   tod6_height_slope_in_a_receding_buffer_pays_lipschitz_on_the_same_compact_box (A k) _ (le_max_left _ _)
 let F(k n:ℕ):K k→ᵇℝ:=BoundedContinuousFunction.mkOfCompact ⟨fun x=>u (lag k n) x.1,(lip k n).continuousOn.restrict⟩
 let X:=fun k:ℕ=>ℝ×(K k→ᵇℝ)
 let f:(k:ℕ)→ℕ→X k:=fun k n=>(s n,F k n)
 have pick(k:ℕ)(r:ℕ→ℕ)(hr:StrictMono r):∃(b:ℕ→ℕ)(a:X k),StrictMono b ∧ Tendsto (fun n=>f k (r (b n))) atTop (𝓝 a):=by
   obtain ⟨c,_,b,hb,cb⟩:=isCompact_Icc.isSeqCompact.subseq_of_frequently_in ((Eventually.of_forall (fun n=>sp (r n))).frequently)
   let g:ℕ→K k→ᵇℝ:=fun n=>F k (r (b n))
   have val(n:ℕ)(x:K k):|g n x|≤(A k).C:=(A k).height _ (le_max_left _ _) x.1 x.2
   have dif(n:ℕ)(x y:K k):|g n x-g n y|≤(A k).C*dist x y^(1:ℝ):=by
     rw [Real.rpow_one];exact (Real.dist_eq _ _ ▸ (lip k (r (b n))).dist_le_mul x.1 x.2 y.1 y.2)
   obtain ⟨w,e,he,ce,_,_⟩:=actualGraph_compact_same_Holder_jet_subsequence g 1 (A k).C zero_lt_one (A k).C.property val dif
   exact ⟨b∘e,(c,w),hb.comp he,(cb.comp he.tendsto_atTop).prodMk_nhds ce⟩
 obtain ⟨d,a,hd,conv⟩:=actualGraph_one_diagonal_for_all_exhaustion_readouts X f pick
 let c:ℝ:=(a 0).1
 have cs:Tendsto (fun n=>s (d n)) atTop (𝓝 c):=continuous_fst.continuousAt.tendsto.comp (conv 0)
 have jet(k:ℕ):Tendsto (fun n=>F k (d n)) atTop (𝓝 (a k).2):=continuous_snd.continuousAt.tendsto.comp (conv k)
 have late(k:ℕ):∀ᶠ n in atTop,lag k (d n)=d n:=(hd.tendsto_atTop.eventually (eventually_ge_atTop (A k).first)).mono (fun _ h=>max_eq_right h)
 have values(k:ℕ)(x:K k):Tendsto (fun n=>u (d n) x.1) atTop (𝓝 ((a k).2 x)):=by
   have h:=((BoundedContinuousFunction.lipschitz_eval_const x).continuous.tendsto (a k).2).comp (jet k)
   apply h.congr';filter_upwards [late k] with n e
   change u (lag k (d n)) x.1=u (d n) x.1;rw [e]
 have hit {x:V}(hx:x∈D):∃k,x∈ball (A k).z (A k).R:=Set.mem_iUnion.mp (cover.symm ▸ hx)
 let h:V→ℝ:=fun x=>if hx:x∈D then (a (Classical.choose (hit hx))).2 ⟨x,ball_subset_closedBall (Classical.choose_spec (hit hx))⟩ else 0
 have agrees(k:ℕ)(x:V)(hx:x∈ball (A k).z (A k).R):h x=(a k).2 ⟨x,ball_subset_closedBall hx⟩:=by
   have xd:x∈D:=by change x∈(D:Set V);rw [←cover];exact Set.mem_iUnion.mpr ⟨k,hx⟩
   simp only [h,dif_pos xd]
   exact tendsto_nhds_unique (values _ ⟨x,ball_subset_closedBall (Classical.choose_spec (hit xd))⟩) (values k ⟨x,ball_subset_closedBall hx⟩)
 have con(k:ℕ)(x:V)(hx:x∈ball (A k).z (A k).R):Tendsto (fun n=>u (d n) x) atTop (𝓝 (h x)):=by
   rw [agrees k x hx];exact values k ⟨x,ball_subset_closedBall hx⟩
 have liph(k:ℕ):LipschitzOnWith (A k).C h (ball (A k).z (A k).R):=by
   apply LipschitzOnWith.of_dist_le_mul
   intro x hx y hy
   apply le_of_tendsto ((con k x hx).dist (con k y hy))
   filter_upwards [late k] with n e
   have hr:=(lip k (d n)).dist_le_mul x (ball_subset_closedBall hx) y (ball_subset_closedBall hy)
   rwa [e] at hr
 refine ⟨d,c,h,hd,isClosed_Icc.mem_of_tendsto cs (.of_forall (fun n=>sp (d n))),cs,?_,liph,?_⟩
 · intro x hx;obtain ⟨k,hk⟩:=hit hx
   exact ((liph k).continuousOn.continuousAt (isOpen_ball.mem_nhds hk)).continuousWithinAt
 · intro k ε ep
   have ne:= (jet k).eventually (ball_mem_nhds (a k).2 ep)
   filter_upwards [ne,late k] with n hn e
   intro x hx;rw [agrees k x hx,←Real.dist_eq]
   let y:K k:=⟨x,ball_subset_closedBall hx⟩
   have rd:dist (F k (d n) y) ((a k).2 y)≤dist (F k (d n)) (a k).2:=BoundedContinuousFunction.dist_coe_le_dist y
   change dist (u (lag k (d n)) x) ((a k).2 y)≤_ at rd
   rw [e] at rd;exact rd.trans_lt hn

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_before_choosing_any_convex_slope_chamber_the_same_receding_finite_fillings_have_one_physical_parameter_and_one_locally_uniform_punctured_height
