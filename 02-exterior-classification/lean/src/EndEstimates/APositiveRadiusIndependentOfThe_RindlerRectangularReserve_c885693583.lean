import C30RTod6OneUniformRectangularAngleReserveAcrossTheWholeClosedParameterIntervalOfTheSameGenuineSignedPositiveEnd

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap Tod4
open Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford
open TopologicalSpace
open scoped BigOperators Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Λ" => (ℝ×(ℝ×Ω))
local notation "X" => ((ℝ×Λ)×E)

/-- The smoothed parameter is a parametrization of the *actual* closed
interval; it never samples fields outside the original deformation. -/
private def tod6_parameter_of_true_normal_aperture(t:ℝ):ℝ:=(1+Real.sin t)/2
private theorem tod6_true_normal_aperture_parameter(t:ℝ):
 tod6_parameter_of_true_normal_aperture t∈Icc (0:ℝ) 1:=by
 constructor <;> dsimp [tod6_parameter_of_true_normal_aperture] <;> linarith [Real.neg_one_le_sin t,Real.sin_le_one t]
private theorem tod6_true_normal_aperture_lift(s:ℝ)(hs:s∈Icc (0:ℝ) 1):
 ∃t∈Icc (-(Real.pi/2)) (Real.pi/2),tod6_parameter_of_true_normal_aperture t=s:=by
 let v:=2*s-1
 refine ⟨Real.arcsin v,⟨Real.neg_pi_div_two_le_arcsin _,Real.arcsin_le_pi_div_two _⟩,?_⟩
 have lo:-1≤v:=by dsimp [v];linarith [hs.1]
 have hi:v≤1:=by dsimp [v];linarith [hs.2]
 rw [tod6_parameter_of_true_normal_aperture,Real.sin_arcsin lo hi];dsimp only [v];ring

/-- From the exact zero-scale form at a single real mark we obtain a genuine
two-variable rectangle, including comparative metrics whose angular centre
moves independently of the small physical radius. Freeze one auxiliary d>0,
and write the physical radius as d·v, the angular shift as d·b. Compact v and b
all have the *same* zero-scale reference. No assumption on raw axis matrices
at nearby points is made and no different chart is chosen. -/
theorem c30rTod6_one_reference_screen_on_the_same_real_signed_writer_pays_all_weighted_prices_for_a_whole_open_set_of_angular_centers_independently_of_the_small_physical_scale_and_parameter
 (g:ℝ→Cov2)(O:Opens E)(y:Ω)(μ ν κ B:ℝ)(mp:0<μ)(np:0<ν)(kp:0<κ)(bp:0≤B)
 (center:c30rTod5LiftArmScreen y∈O)
 (sm:∀s∈Icc (0:ℝ) 1,∀x∈O,∀i j:Ix4,ContDiffAt ℝ ∞ (fun q:ℝ×E=>g q.1 q.2 i j) (s,x))
 (split:∀s∈Icc (0:ℝ) 1,c30rTod6EveryActualCanonicalAxisSplitsIntoItsOwnPositiveNormalScaleAndScreen (g s (c30rTod5LiftArmScreen y))):
 let cr:=(2*κ)⁻¹;let R:=1+(2*B+2)/cr
 ∃ca>0,let A:=1+(2*B+2)/ca
 ∃d>0,∃a b C L:ℝ,0<R ∧ 0<A ∧ 0≤a ∧ 0≤b ∧ 0≤C ∧ 0<L ∧
 let φ:=c30rTod5TrueRectangularLogWallClock cr ca (B+1)
 ∀s∈Icc (0:ℝ) 1,∀u∈closedBall y d,∀ε∈Icc (0:ℝ) d,∀z∈c30rTod5ClosedRectangularPhysicalComparisonBox B R A,
 let D:=c30rTod5NativePositiveRindlerWeightedZoom (g s) μ ν κ (ε,u)
 c30rTod5LiftArmScreen u+ε • actualTwoRatioRindlerShape μ ν κ z∈O ∧ IsUnit (D z).det ∧ C30RLead14OriginalWeightedReserve D φ z a b C L:=by
 classical
 intro cr R
 obtain ⟨ca,cp,δ,dp,a₀,b₀,C₀,L₀,rp,ap,_,_,_,lp,old⟩:=
  c30rTod6_one_angular_mark_of_a_genuine_signed_canonical_family_has_one_closed_scale_and_all_weighted_wall_prices_uniform_over_the_entire_physical_parameter g O y μ ν κ B mp np kp bp center sm split
 let A:=1+(2*B+2)/ca;let φ:=c30rTod5TrueRectangularLogWallClock cr ca (B+1)
 let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 let σ:=tod6_parameter_of_true_normal_aperture
 have ss:ContDiff ℝ ∞ σ:=(contDiff_const.add Real.contDiff_sin).div_const 2
 have ps:ContDiff ℝ ∞ ψ:=(both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1
 have foot:ContDiff ℝ ∞ c30rTod5LiftArmScreen:=by
  change ContDiff ℝ ∞ (fun a:Ω=>a.1 • eAxis 2+a.2 • eAxis 3)
  exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)
 let f:X→E:=fun q=>c30rTod5LiftArmScreen (y+q.1.1 • q.1.2.2.2)+(q.1.1*q.1.2.2.1) • ψ q.2
 let D:ℝ×Λ→Cov2:=fun p=>c30rTod5NativePositiveRindlerWeightedZoom (g (σ p.2.1)) μ ν κ (p.1*p.2.2.1,y+p.1 • p.2.2.2)
 have fd:ContDiff ℝ ∞ f:=by
  have a:ContDiff ℝ ∞ (fun q:X=>y+q.1.1 • q.1.2.2.2):=by fun_prop
  have e:ContDiff ℝ ∞ (fun q:X=>q.1.1*q.1.2.2.1):=by fun_prop
  exact (foot.comp a).add (e.smul (ps.comp contDiff_snd))
 let T:Set X:=f ⁻¹' (O:Set E)∩{q:X|0<axisRead 1 q.2}
 have To:IsOpen T:=(O.isOpen.preimage fd.continuous).inter (isOpen_Ioi.preimage ((axisRead 1).continuous.comp continuous_snd))
 let K:=(Icc (-(Real.pi/2)) (Real.pi/2)×ˢ(Icc (0:ℝ) 1×ˢclosedBall (0:Ω) 1))×ˢ Z
 have Kc:IsCompact K:=(isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))).prod
  (c30rTod5_the_actual_four_dimensional_comparison_box_is_compact_in_the_true_linear_physical_slots B R A)
 let tr:X→ℝ×E:=fun q=>(σ q.1.2.1,f q)
 have trd:ContDiff ℝ ∞ tr:=(ss.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).prodMk fd
 have smooth(i j:Ix4):ContDiffOn ℝ ∞ (fun q:X=>D q.1 q.2 i j) T:=by
  intro q hq
  have raw(k l:Ix4):ContDiffAt ℝ ∞ (fun w:X=>g (σ w.1.2.1) (f w) k l) q:=by
   change ContDiffAt ℝ ∞ ((fun v:ℝ×E=>g v.1 v.2 k l)∘tr) q
   exact (sm _ (tod6_true_normal_aperture_parameter _) _ hq.1 k l).comp q trd.contDiffAt
  have J(k l:Ix4):ContDiff ℝ ∞ (fun w:X=>normalizedRindlerShapeJacobian ψ w.2 k l):=by
   have col:ContDiff ℝ ∞ (fun z:E=>fderiv ℝ ψ z (eAxis l)):=(ps.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
   exact (axisRead k).contDiff.comp (col.comp contDiff_snd)
  change ContDiffWithinAt ℝ ∞ (fun w:X=>∑k:Ix4,(∑l:Ix4,normalizedRindlerShapeJacobian ψ w.2 l i*g (σ w.1.2.1) (f w) l k)*normalizedRindlerShapeJacobian ψ w.2 k j) T q
  exact (ContDiffAt.sum (fun k _=>(ContDiffAt.sum (fun l _=>(J l i).contDiffAt.mul (raw l k))).mul (J k j).contDiffAt)).contDiffWithinAt
 have zero(p:Λ×E)(hp:p∈K):
     (((0:ℝ),p.1),p.2)∈T ∧ (D (0,p.1) p.2).det≠0 ∧ 0<graphActualClockSquare (D (0,p.1)) φ p.2:=by
  have orig:=old (σ p.1.1) (tod6_true_normal_aperture_parameter _) 0 ⟨le_rfl,dp.le⟩ p.2 hp.2
  have eq:D (0,p.1)=c30rTod5NativePositiveRindlerWeightedZoom (g (σ p.1.1)) μ ν κ (0,y):=by simp only [D,zero_mul,zero_smul,add_zero]
  rw [eq]
  refine ⟨⟨?_,(Real.exp_pos _).trans_le hp.2.2.1.1⟩,orig.2.1.ne_zero,lp.trans_le orig.2.2.hL⟩
  change c30rTod5LiftArmScreen (y+(0:ℝ) • p.1.2.2)+((0:ℝ)*p.1.2.1) • ψ p.2∈O
  simpa only [zero_smul,zero_mul,add_zero] using center
 have crp:0<cr:=inv_pos.mpr (mul_pos (by norm_num) kp)
 have φr:ContDiffOn ℝ ∞ φ {z:E|0<axisRead 1 z}:=(c30rTod5_the_true_physical_rectangular_wall_has_its_exact_log_radial_and_two_angular_covector_components B cr ca bp crp cp (eAxis 1) (by simp [axisRead,eAxis])).1
 obtain ⟨d,hd,a,b,C,L,ac,bc,cc,lc,all⟩:=
  c30rTod5_the_actual_rindler_or_harmonic_zoom_pays_uniform_written_angle_reserve_on_one_compact_family_of_original_angular_centers D φ T To K Kc
   (fun p hp=>(zero p hp).1) smooth (φr.comp contDiffOn_snd (fun _ h=>h.2)) (fun p hp=>(zero p hp).2.1) (fun p hp=>(zero p hp).2.2)
 refine ⟨ca,cp,d,hd,a,b,C,L,rp,ap,ac,bc,cc,lc,?_⟩
 intro φ' s hs u hu ε he z hz
 obtain ⟨t,ht,es⟩:=tod6_true_normal_aperture_lift s hs
 let b':Ω:=d⁻¹ • (u-y)
 let v:=ε/d
 have ub:‖u-y‖≤d:=by simpa only [mem_closedBall,dist_eq_norm] using hu
 have v0:0≤v:=div_nonneg he.1 hd.le
 have v1:v≤1:=(div_le_iff₀ hd).mpr (by simpa using he.2)
 have cb:b'∈closedBall (0:Ω) 1:=by
  rw [mem_closedBall,dist_zero_right]
  calc
   ‖b'‖=d⁻¹*‖u-y‖:=by rw [show b'=d⁻¹ • (u-y) from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]
   _≤d⁻¹*d:=mul_le_mul_of_nonneg_left ub (inv_nonneg.mpr hd.le)
   _=1:=inv_mul_cancel₀ hd.ne'
 have er:d*v=ε:=by dsimp [v];field_simp
 have ur:y+d • b'=u:=by rw [show b'=d⁻¹ • (u-y) from rfl,smul_smul,mul_inv_cancel₀ hd.ne',one_smul];abel
 let p:Λ:=(t,(v,b'))
 have pk:(p,z)∈K:=⟨⟨ht,⟨⟨v0,v1⟩,cb⟩⟩,hz⟩
 have val:=all d ⟨hd.le,le_rfl⟩ (p,z) pk
 change ((c30rTod5LiftArmScreen (y+d • b')+(d*v) • ψ z ∈O ∧ 0<axisRead 1 z) ∧
  IsUnit (c30rTod5NativePositiveRindlerWeightedZoom (g (σ t)) μ ν κ (d*v,y+d • b') z).det ∧
  C30RLead14OriginalWeightedReserve (c30rTod5NativePositiveRindlerWeightedZoom (g (σ t)) μ ν κ (d*v,y+d • b')) φ z a b C L) at val
 rw [er,ur,show σ t=s from es] at val
 exact ⟨val.1.1,val.2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_one_reference_screen_on_the_same_real_signed_writer_pays_all_weighted_prices_for_a_whole_open_set_of_angular_centers_independently_of_the_small_physical_scale_and_parameter
