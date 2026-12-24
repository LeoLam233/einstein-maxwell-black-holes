import C30RTod5EverySelectedPositiveFiniteCapRegraphsTheSameActualOldSectionInItsOwnFixedCorotatingAngleAtAllTimesR4
import TOD2_FORWARD_KN_ACTUAL_AN_ORIGINAL_NULL_HORIZON_ORBIT_PRODUCES_A_TRUE_VANISHING_KILLING_NORM_SEQUENCE_ON_EVERY_PHYSICAL_SECTION_M48
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric ContinuousLinearMap TopologicalSpace Tod4 Tod3.RestHarmonic Tod3.Recovery
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "PC" => (RModel.prod I₂)
variable {M S:Type*}[TopologicalSpace M][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 [ChartedSpace E M][IsManifold STModel ∞ M][TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]
local notation "Q" => C30RBase H

/-- Use the chosen original angular action in the actual signed time unit. -/
def c30rTod6NativeFiniteClockPhase (A:StationaryFlow C)(rate σ:ℝ):StationaryFlow C where
 eval t y:=A.eval (rate*(σ*t)) y
 zero y:=by simp [A.zero]
 add s t y:=by simp only [mul_add,A.add]

/-- Original timelikeness is insensitive to which one of the two true
signed clock units parametrizes a given genuine stationary orbit. -/
private theorem originalTimelikeInEitherActualSignedUnit6 (H:ClassificationInput (M:=M) (S:=S))
 (v:ℝ→M)(t σ:ℝ)(unit:σ^2=1)(d:MDifferentiableAt RModel STModel v (σ*t))
 (tim:H.g (v (σ*t)) (velocity v (σ*t)) (velocity v (σ*t))<0):
 let c:=fun r:ℝ=>v (σ*r)
 H.g (c t) (velocity c t) (velocity c t)<0:=by
 intro c
 let a:=fun r:ℝ=>σ*r
 have da:HasDerivAt a σ t:=by simpa only [a,id_eq,mul_one] using (hasDerivAt_id t).const_mul σ
 have va:mfderiv RModel RModel a t (1:ℝ)=σ:=by
   rw [mfderiv_eq_fderiv]
   change fderiv ℝ a t (1:ℝ)=σ
   rw [da.hasFDerivAt.fderiv]
   change (1:ℝ)*σ=σ
   simp
 have vc:velocity c t=σ • velocity v (σ*t):=by
   change mfderiv RModel STModel (v∘a) t (1:ℝ)=_
   rw [mfderiv_comp t d da.differentiableAt.mdifferentiableAt]
   change mfderiv RModel STModel v (a t) (mfderiv RModel RModel a t (1:ℝ))=_
   rw [va]
   calc
     (mfderiv RModel STModel v (a t)) σ=(mfderiv RModel STModel v (a t)) (σ • (1:ℝ)):=by simp
     _=σ • velocity v (σ*t):=(mfderiv RModel STModel v (a t)).map_smul σ (1:ℝ)
 change H.g (v (σ*t)) (velocity c t) (velocity c t)<0
 rw [vc]
 simpa only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,←mul_assoc,←sq,unit,one_mul] using tim

/-- The cap is the actual selected cap of a positive-gravity original end.
Its single zero-time price controls its whole corotating orbit, through any
number of angle charts; the same cap motion supplies joint smoothness in
all three spatial variables and time wherever they are actually written.
The stationary gap is transported from its real zero-time representative. -/
theorem c30rTod6_the_same_selected_original_positive_cap_supplies_the_genuine_physical_timelike_columns_and_full_smooth_material_chart_for_both_true_time_signs_at_all_real_times
 (N:RestActualOriginalPhysicalEndReceipt H τ)(e:OpenPartialHomeomorph Q (ℝ×C))
 (a l κ:ℝ)(kp:0<κ)(target:e.target=Ioi a×ˢ(univ:Set C))
 (X:C30RTod5FixedNativePhysicalTerminalCapAngles C)(phase:C30RTod5ActualCommonCapAngularPhase X)
 (travel:C30RTod5ActualOldInnerPhysicalTravel N e l κ X phase)
 (gap:∀q:Q,c30rOriginalF H (N.product (0,q)).val<1):
 letI:=H.actualOrbitChartedSpace
 ContMDiffOn PC CutModel ∞ e.symm e.target →
 ∃b:ℝ,a<b ∧ l<b ∧ ∀σ:ℝ,σ^2=1→
 let P:=c30rTod6NativeFiniteClockPhase phase.action phase.ang σ
 let q:=fun (d:ℝ)(w:C)(t:ℝ)=>e.symm (d,P.eval (-t) w)
 let Y:=fun (d:ℝ)(w:C)(t:ℝ)=>(N.product (σ*t,q d w t)).val
 ContMDiff PC I₂ ∞ (fun z:ℝ×C=>P.eval z.1 z.2) ∧
 (∀d>b,∀w:C,ContMDiff RModel CutModel ∞ (q d w) ∧ ∀t:ℝ,
   c30rOriginalF H (Y d w t)<1 ∧ H.g (Y d w t) (velocity (Y d w) t) (velocity (Y d w) t)<0) ∧
 ∀(depth:V→ℝ)(angle:V→C)(x:V)(t:ℝ),b<depth x→ContDiffAt ℝ ∞ depth x→
   ContMDiffAt 𝓘(ℝ,V) I₂ ∞ angle x→
   ContMDiffAt 𝓘(ℝ,V×ℝ) CutModel ∞ (fun z:V×ℝ=>q (depth z.1) (angle z.1) z.2) (x,t):=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro es
 obtain ⟨δ,δp,t₀⟩:=travel
 let b:=max (max a l) (max (-Real.log δ) 0)+1
 have ab:a<b:=((le_max_left a l).trans (le_max_left _ _)).trans_lt (lt_add_one _)
 have lb:l<b:=((le_max_right a l).trans (le_max_left _ _)).trans_lt (lt_add_one _)
 have ep(d:ℝ)(db:b<d):Real.exp (-d)<δ:=by
   have z:-Real.log δ<d:=((le_max_left (-Real.log δ) 0).trans (le_max_right _ _)).trans_lt ((lt_add_one _).trans db)
   have h:=Real.exp_lt_exp.mpr (neg_lt_neg z)
   rwa [neg_neg,Real.exp_log δp] at h
 let A:=fun t:ℝ=>phase.action.eval (phase.ang*t)
 have add(s t:ℝ)(y:C):A (s+t) y=A s (A t y):=by simp only [A,mul_add,phase.action.add]
 have As:ContMDiff PC I₂ ∞ (fun z:ℝ×C=>A z.1 z.2):=phase.smooth.comp ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd)
 let q₀(d:ℝ)(y:C)(t:ℝ):Q:=e.symm (d,A (-t) y)
 let v(d:ℝ)(y:C)(t:ℝ):M:=(N.product (t,q₀ d y t)).val
 have inside(d:ℝ)(db:b<d)(y:C):(d,y)∈e.target:=by rw [target];exact ⟨ab.trans db,mem_univ _⟩
 have qd(d:ℝ)(db:b<d)(y:C):ContMDiff RModel CutModel ∞ (q₀ d y):=by
   have z:ContMDiff RModel PC ∞ (fun t:ℝ=>(d,A (-t) y)):=contMDiff_const.prodMk (As.comp (contMDiff_id.neg.prodMk contMDiff_const))
   exact contMDiffOn_univ.mp (es.comp z.contMDiffOn (fun t _=>inside d db _))
 have vd(d:ℝ)(db:b<d)(y:C):ContMDiff RModel STModel ∞ (v d y):=
   (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp (N.productSmooth.comp (contMDiff_id.prodMk (qd d db y)))
 have tim(d:ℝ)(db:b<d)(y:C)(t:ℝ):H.g (v d y t) (velocity (v d y) t) (velocity (v d y) t)<0:=by
   have same:=c30rTod5_the_actual_old_corotating_trajectory_keeps_its_true_zero_time_square_at_every_real_time N (fun y:C=>e.symm (d,y)) A add t y (fun y t=>(vd d db y).mdifferentiableAt (by simp))
   change H.g (v d y t) (velocity (v d y) t) (velocity (v d y) t)=H.g (v d (A (-t) y) 0) (velocity (v d (A (-t) y)) 0) (velocity (v d (A (-t) y)) 0) at same
   rw [same]
   have raw:=t₀ d (lb.trans db) (ep d db) (A (-t) y)
   dsimp only at raw
   rw [if_neg kp.ne'] at raw
   let c:=fun s:ℝ=>(N.product (s,e.symm (d,phase.action.eval (-phase.ang*s) (A (-t) y)))).val
   change H.g (c 0) (velocity c 0) (velocity c 0)<0 at raw
   have eq:c=v d (A (-t) y):=by funext s;dsimp only [c,v,q₀,A];rw [show -phase.ang*s=phase.ang*(-s) by ring]
   rwa [eq] at raw
 refine ⟨b,ab,lb,?_⟩
 intro σ unit P q Y
 have Ps:ContMDiff PC I₂ ∞ (fun z:ℝ×C=>P.eval z.1 z.2):=As.comp ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd)
 refine ⟨Ps,?_,?_⟩
 · intro d db y
   have eq:q d y=fun t:ℝ=>q₀ d y (σ*t):=by funext t;change e.symm (d,A (σ*(-t)) y)=e.symm (d,A (-(σ*t)) y); rw [mul_neg]
   have s:ContMDiff RModel CutModel ∞ (q d y):=by rw [eq];exact (qd d db y).comp (contMDiff_const.mul contMDiff_id)
   refine ⟨s,?_⟩;intro t
   have fg:c30rOriginalF H (Y d y t)=c30rOriginalF H (N.product (0,q d y t)).val:=by
     change c30rOriginalF H (N.product (σ*t,q d y t)).val=_
     rw [N.flow (σ*t) (q d y t)]
     exact congrArg Neg.neg (kn_actual_the_squared_stationary_norm_is_the_same_on_a_point_and_every_original_translated_representative H _ _)
   refine ⟨fg ▸ gap _,?_⟩
   have vel: Y d y=fun t:ℝ=>v d y (σ*t):=by funext t;change (N.product (σ*t,q d y t)).val=_;rw [eq]
   rw [vel]
   exact originalTimelikeInEitherActualSignedUnit6 H (v d y) t σ unit ((vd d db y).mdifferentiableAt (by simp)) (tim d db y (σ*t))
 · intro depth angle x t deep ds ang
   let z:V×ℝ:=(x,t)
   have fstC:ContMDiffAt 𝓘(ℝ,V×ℝ) 𝓘(ℝ,V) ∞ (fun v:V×ℝ=>v.1) z:=contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
   have ds':ContMDiffAt 𝓘(ℝ,V×ℝ) RModel ∞ (fun v:V×ℝ=>depth v.1) z:=(contMDiffAt_iff_contDiffAt.mpr ds).comp z fstC
   have as':ContMDiffAt 𝓘(ℝ,V×ℝ) I₂ ∞ (fun v:V×ℝ=>angle v.1) z:=ang.comp z fstC
   have negs:ContMDiffAt 𝓘(ℝ,V×ℝ) RModel ∞ (fun v:V×ℝ=>-v.2) z:=contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd.neg
   have pair:ContMDiffAt 𝓘(ℝ,V×ℝ) PC ∞ (fun v:V×ℝ=>(depth v.1,P.eval (-v.2) (angle v.1))) z:=ds'.prodMk (Ps.contMDiffAt.comp z (negs.prodMk as'))
   exact (es.contMDiffAt (e.open_target.mem_nhds (inside _ deep _))).comp z pair

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_selected_original_positive_cap_supplies_the_genuine_physical_timelike_columns_and_full_smooth_material_chart_for_both_true_time_signs_at_all_real_times
