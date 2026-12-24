import C30RTod6OneUniformRectangularAngleReserveAcrossTheWholeClosedParameterIntervalOfTheSameGenuineSignedPositiveEnd

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap Tod4 Tod3.StationaryTransform Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci
open TopologicalSpace
open scoped BigOperators Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Bil" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)
local notation "T" => Icc (0:ℝ) 1
local notation "Par" => ((ℝ×Ω)×ℝ)
local notation "Pts" => (T×E)

/-- The computed time row at e=0 is a statement about the true positive
screen. It does not identify a nonexisting corner with a spacetime event. -/
private theorem tod6_the_material_axis_matrix_is_the_static_diagonal_time_model
 (g:Cov2)(y:Ω)(h:ℝ)(γ:Bil)(hp:0<h)(sy:∀u v,γ u v=γ v u)(po:∀u:Ω,u≠0→0<γ u u)
 (read:∀i j:Ix4,g (c30rTod5LiftArmScreen y) i j=h/2*(eAxis i 0*eAxis j 1+eAxis i 1*eAxis j 0)+γ (eAxis i 2,eAxis i 3) (eAxis j 2,eAxis j 3))
 (μ ν κ:ℝ)(z:E):c30rTod5NativePositiveRindlerWeightedZoom g μ ν κ (0,y) z=
 actualUnequalRindlerStaticFourGram (h*μ*ν) 1 1 κ (axisRead 1 z) γ:=by
 let m:=g (c30rTod5LiftArmScreen y)
 have D:=the_two_ratio_receiving_Jacobian_of_the_actual_split_angular_axis_reads_the_true_static_pressure_comparison_matrix_with_its_original_positive_screen
  m h γ hp sy po read
 have m₀:m 0 1=h/2:=by rw [show m 0 1=_ from read 0 1];simp [eAxis,show ((0,0):Ω)=0 from rfl]
 have mb:actualRindlerAngularBlock m=!![γ (1,0) (1,0),γ (1,0) (0,1);γ (0,1) (1,0),γ (0,1) (0,1)]:=by
  ext i j
  change g (c30rTod5LiftArmScreen y) i.succ.succ j.succ.succ=_
  rw [read]
  fin_cases i <;> fin_cases j <;>simp [eAxis]
 have z₀:c30rTod5RindlerStationaryShear 0=1:=by ext i j;fin_cases i <;>fin_cases j <;>rfl
 have same:2*μ*ν*m 0 1=h*μ*ν:=by rw [m₀];ring
 have v:=D.2.2.2 μ ν κ z
 dsimp only at v
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 change (normalizedRindlerShapeJacobian ψ z).transpose *g (c30rTod5LiftArmScreen y+(0:ℝ) • ψ z)*normalizedRindlerShapeJacobian ψ z=_
 rw [zero_smul,add_zero,v,same,mb]
 simp only [c30rTod5RindlerStationaryPhysicalMatrix,z₀,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
 ext i j;fin_cases i <;>fin_cases j <;>simp [c30rTod5RindlerStationaryDiagonal,actualUnequalRindlerStaticFourGram,axisRead] <;>ring



private theorem tod6_small_continuous_temporal_sum {Y I:Type*} [TopologicalSpace Y]
 (u:Finset I) {f:I→Y→ℝ} {q:Y} (h:∀i∈u,ContinuousAt (f i) q):
 ContinuousAt (fun y=>u.sum (fun i=>f i y)) q:=by
 classical
 induction u using Finset.induction_on with
 | empty => simpa only [Finset.sum_empty] using (continuousAt_const:ContinuousAt (fun _:Y=>(0:ℝ)) q)
 | @insert i u hi ih =>
   have hc:=h i (Finset.mem_insert_self i u)
   have ht:=ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))
   simpa only [Finset.sum_insert hi,Pi.add_def] using hc.add ht



private theorem tod6_the_two_strict_time_signs_hold_for_the_actual_frozen_metric
 (g:Cov2)(y:Ω)(μ ν κ:ℝ)(mp:0<μ)(np:0<ν)(kp:0<κ)(z:E)(zp:0<axisRead 1 z)
 (split:c30rTod6EveryActualCanonicalAxisSplitsIntoItsOwnPositiveNormalScaleAndScreen (g (c30rTod5LiftArmScreen y))):
 let D:=c30rTod5NativePositiveRindlerWeightedZoom g μ ν κ (0,y) z
 D.det≠0 ∧ D 0 0<0 ∧ D⁻¹ 0 0<0:=by
 intro D
 obtain ⟨h,γ,hp,sy,po,read⟩:=split
 let α:=h*μ*ν;have ap:0<α:=mul_pos (mul_pos hp mp) np
 have e:D=actualUnequalRindlerStaticFourGram α 1 1 κ (axisRead 1 z) γ:=
  tod6_the_material_axis_matrix_is_the_static_diagonal_time_model g y h γ hp sy po read μ ν κ z
 have zero:c30rTod5NativeSharpEndScreen γ (0:Ω) 0=γ:=by
  apply ContinuousLinearMap.ext;intro u
  apply ContinuousLinearMap.ext;intro v
  simp [c30rTod5NativeSharpEndScreen,c30rTod5NativeEndRankCoefficient,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply]
 have re:actualUnequalRindlerStaticFourGram α 1 1 κ (axisRead 1 z) γ=
  actualUnequalRindlerStaticFourGram 1 α 1 κ (axisRead 1 z) ((1:ℝ) • c30rTod5NativeSharpEndScreen γ (0:Ω) 0):=by
  rw [zero,one_smul];simp only [actualUnequalRindlerStaticFourGram,one_mul,mul_one]
 have pair:= (the_static_true_two_normal_rindler_barrier_matrix_owns_its_uniformly_temporal_signature_and_its_exact_inverse_clock_for_its_own_unequal_normal_ratios
  γ 0 sy po 0 1 α 1 κ (axisRead 1 z) le_rfl zero_lt_one ap zero_lt_one kp zp).2.2.2
 change (actualUnequalRindlerStaticFourGram 1 α 1 κ (axisRead 1 z) ((1:ℝ) • c30rTod5NativeSharpEndScreen γ (0:Ω) 0)).det<0 ∧
  ((actualUnequalRindlerStaticFourGram 1 α 1 κ (axisRead 1 z) ((1:ℝ) • c30rTod5NativeSharpEndScreen γ (0:Ω) 0))⁻¹ 0 0)<0 at pair
 rw [←re,←e] at pair
 have tt:D 0 0= -(α*1*1*κ^2*(axisRead 1 z)^2):=by rw [e];rfl
 exact ⟨pair.1.ne,tt ▸ neg_neg_of_pos (by positivity),pair.2⟩

/-- On a whole marked angular neighbourhood *both* the actual time-coordinate
vector and its dual covector have an explicit common strict Lorentzian
margin for all original canonical parameters. The auxiliary third radius is
a continuity variable for the lower bound itself, independent of all e,y. -/
theorem c30rTod6_the_original_signed_Rindler_zoom_pays_a_uniform_strict_price_for_both_its_time_line_and_its_time_covector
 (g:ℝ→Cov2)(O:Opens E)(y:Ω)(μ ν κ:ℝ)(mp:0<μ)(np:0<ν)(kp:0<κ)
 (center:c30rTod5LiftArmScreen y∈O)
 (sm:∀s∈T,∀x∈O,∀i j:Ix4,ContDiffAt ℝ ∞ (fun q:ℝ×E=>g q.1 q.2 i j) (s,x))
 (split:∀s∈T,c30rTod6EveryActualCanonicalAxisSplitsIntoItsOwnPositiveNormalScaleAndScreen (g s (c30rTod5LiftArmScreen y)))
 (Z:Set E)(zc:IsCompact Z)(rad:∀z∈Z,0<axisRead 1 z):
 ∃d>0,∃m>0,∀u∈closedBall y d,∀ε∈Icc (0:ℝ) d,∀s∈T,∀z∈Z,
 let D:=c30rTod5NativePositiveRindlerWeightedZoom (g s) μ ν κ (ε,u) z
 D.det≠0 ∧ D 0 0≤ -m ∧ D⁻¹ 0 0≤ -m:=by
 classical
 let v₀:Par:=((0,y),0)
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 let s:Par×Pts→ℝ:=fun q=>q.2.1.1
 let f:Par×Pts→E:=fun q=>c30rTod5LiftArmScreen q.1.1.2+q.1.1.1 • ψ q.2.2
 let D:Par×Pts→Matrix Ix4 Ix4 ℝ:=fun q=>c30rTod5NativePositiveRindlerWeightedZoom (g (s q)) μ ν κ q.1.1 q.2.2
 let V:Set (Par×Pts):={q|f q∈O ∧ (D q).det≠0 ∧ D q 0 0 < -q.1.2 ∧ (D q)⁻¹ 0 0 < -q.1.2}
 have ps:ContDiff ℝ ∞ ψ:=(both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1
 have fc:Continuous f:=by
  have lift:Continuous c30rTod5LiftArmScreen:=continuous_fst.smul continuous_const |>.add (continuous_snd.smul continuous_const)
  have a:Continuous (fun q:Par×Pts=>q.1.1.2):=continuous_snd.comp (continuous_fst.comp continuous_fst)
  have e:Continuous (fun q:Par×Pts=>q.1.1.1):=continuous_fst.comp (continuous_fst.comp continuous_fst)
  exact (lift.comp a).add (e.smul (ps.continuous.comp (continuous_snd.comp continuous_snd)))
 have sc:Continuous s:=continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
 have vo:IsOpen V:=by
  apply isOpen_iff_mem_nhds.mpr;intro q hq
  have loc:f q∈O:=hq.1
  have tr:Continuous (fun w:Par×Pts=>(s w,f w)):=sc.prodMk fc
  have raw(i j:Ix4):ContinuousAt (fun w:Par×Pts=>g (s w) (f w) i j) q:=by
   let t:Par×Pts→ℝ×E:=fun w=>(s w,f w)
   change ContinuousAt ((fun v:ℝ×E=>g v.1 v.2 i j)∘t) q
   have pa:ContinuousAt (fun v:ℝ×E=>g v.1 v.2 i j) (t q):=(sm (s q) q.2.1.2 (f q) loc i j).continuousAt
   exact pa.comp (f:=t) tr.continuousAt
  have jc(i j:Ix4):Continuous (fun w:Par×Pts=>normalizedRindlerShapeJacobian ψ w.2.2 i j):=by
   have col:ContDiff ℝ ∞ (fun z:E=>fderiv ℝ ψ z (eAxis j)):=(ps.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
   exact (axisRead i).continuous.comp (col.continuous.comp (continuous_snd.comp continuous_snd))
  have mat:ContinuousAt D q:=by
   apply continuousAt_pi.mpr;intro i;apply continuousAt_pi.mpr;intro j
   change ContinuousAt (fun w:Par×Pts=>∑k:Ix4,(∑l:Ix4,normalizedRindlerShapeJacobian ψ w.2.2 l i*g (s w) (f w) l k)*normalizedRindlerShapeJacobian ψ w.2.2 k j) q
   exact tod6_small_continuous_temporal_sum _ (fun k _=>(tod6_small_continuous_temporal_sum _ (fun l _=>(jc l i).continuousAt.mul (raw l k))).mul (jc k j).continuousAt)
  have det:ContinuousAt (fun w:Par×Pts=>(D w).det) q:=continuous_id.matrix_det.continuousAt.comp (f:=D) mat
  have rInv:ContinuousAt (Ring.inverse:ℝ→ℝ) (D q).det:=by
   rw [show (Ring.inverse:ℝ→ℝ)=(fun x:ℝ=>x⁻¹) from funext (fun x=>Ring.inverse_eq_inv x)]
   exact continuousAt_inv₀ hq.2.1
  have inv:ContinuousAt (fun w:Par×Pts=>(D w)⁻¹) q:=(continuousAt_matrix_inv (D q) rInv).comp (f:=D) mat
  have cov:=continuousAt_pi.mp (continuousAt_pi.mp mat (0:Ix4)) (0:Ix4)
  have con:=continuousAt_pi.mp (continuousAt_pi.mp inv (0:Ix4)) (0:Ix4)
  have bd:Continuous (fun w:Par×Pts=> -w.1.2):=(continuous_snd.comp continuous_fst).neg
  have a:∀ᶠ w in 𝓝 q,f w∈O:=fc.continuousAt (O.isOpen.mem_nhds loc)
  have b:∀ᶠ w in 𝓝 q,(D w).det≠0:=det (isOpen_compl_singleton.mem_nhds (show (D q).det∈({0}ᶜ:Set ℝ) from hq.2.1))
  have c:∀ᶠ w in 𝓝 q,D w 0 0< -w.1.2:=cov.eventually_lt bd.continuousAt hq.2.2.1
  have d:∀ᶠ w in 𝓝 q,(D w)⁻¹ 0 0< -w.1.2:=con.eventually_lt bd.continuousAt hq.2.2.2
  exact a.and (b.and (c.and d))
 let K:Set Pts:=(univ:Set T)×ˢZ
 have zk:IsCompact K:=isCompact_univ.prod zc
 have inc:({v₀}:Set Par)×ˢK⊆V:=by
  rintro ⟨v,⟨s₀,z⟩⟩ ⟨hv,_,hz⟩
  have hv':v=v₀:=hv;subst v
  have start:=tod6_the_two_strict_time_signs_hold_for_the_actual_frozen_metric (g s₀.1) y μ ν κ mp np kp z (rad z hz) (split s₀.1 s₀.2)
  change c30rTod5LiftArmScreen y+(0:ℝ) • ψ z∈O ∧ _ 
  simpa only [v₀,D,s,zero_smul,add_zero,neg_zero] using And.intro center start
 obtain ⟨G,F,go,_,single,frame,within⟩:=generalized_tube_lemma isCompact_singleton zk vo inc
 have gn:G∈𝓝 v₀:=go.mem_nhds (single (mem_singleton v₀))
 obtain ⟨e,ep,eb⟩:=Metric.mem_nhds_iff.mp gn
 let h:=e/2;have hp:0<h:=half_pos ep;have he:h<e:=half_lt_self ep
 refine ⟨h,hp,h,hp,?_⟩
 intro u hu ε hm s₀ hs z hz B
 have w:(((ε,u),h):Par)∈G:=by
  apply eb
  change dist (((ε,u),h):Par) ((0,y),0)<e
  rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
  have er:dist ε 0<e:=by simpa only [Real.dist_eq,sub_zero,abs_of_nonneg hm.1] using hm.2.trans_lt he
  have hr:dist h 0<e:=by simpa only [Real.dist_eq,sub_zero,abs_of_pos hp] using he
  exact ⟨⟨er,(Metric.mem_closedBall.mp hu).trans_lt he⟩,hr⟩
 have k:((⟨s₀,hs⟩,z):Pts)∈F:=frame ⟨mem_univ _,hz⟩
 have x:=within (show ((((ε,u),h):Par),((⟨s₀,hs⟩,z):Pts))∈G×ˢF from ⟨w,k⟩)
 exact ⟨x.2.1,x.2.2.1.le,x.2.2.2.le⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_signed_Rindler_zoom_pays_a_uniform_strict_price_for_both_its_time_line_and_its_time_covector
