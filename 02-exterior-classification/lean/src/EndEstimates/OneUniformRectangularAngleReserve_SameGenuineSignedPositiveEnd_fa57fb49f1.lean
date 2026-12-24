import C30RTod5TheSameSignedPositiveRindlerWriterItselfPaysTheTrueRectangularWeightedAngleReserveOnItsLiteralPhysicalNormalAndAngularBlowupR2

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap Tod4
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford
open TopologicalSpace
open scoped BigOperators Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Bil" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)
local notation "Z" => ((ℝ×ℝ)×E)

/-- This reparameterization has image the entire *closed* physical interval.
It supplies a genuinely smooth open parameter chart for compact estimates without
requiring the field jets to be smooth at external deformation parameters. -/
private def c30rRulerParameter (t:ℝ):ℝ:=(1+Real.sin t)/2
private theorem c30rRulerParameter_range(t:ℝ):c30rRulerParameter t∈Icc (0:ℝ) 1:=by
 constructor <;> dsimp [c30rRulerParameter] <;> linarith [Real.neg_one_le_sin t,Real.sin_le_one t]
private theorem c30rRulerParameter_lift(s:ℝ)(hs:s∈Icc (0:ℝ) 1):
 ∃t∈Icc (-(Real.pi/2)) (Real.pi/2),c30rRulerParameter t=s:=by
 let v:=2*s-1
 refine ⟨Real.arcsin v,⟨Real.neg_pi_div_two_le_arcsin _,Real.arcsin_le_pi_div_two _⟩,?_⟩
 have lo:-1≤v:=by dsimp [v];linarith [hs.1]
 have hi:v≤1:=by dsimp [v];linarith [hs.2]
 rw [c30rRulerParameter,Real.sin_arcsin lo hi]
 dsimp only [v];ring

def c30rTod6EveryActualCanonicalAxisSplitsIntoItsOwnPositiveNormalScaleAndScreen
 (m:Matrix Ix4 Ix4 ℝ):Prop:=
 ∃h:ℝ,∃γ:Bil,0<h ∧ (∀u v,γ u v=γ v u) ∧ (∀u:Ω,u≠0→0<γ u u) ∧
 ∀i j:Ix4,m i j=h/2*(eAxis i 0*eAxis j 1+eAxis i 1*eAxis j 0)+γ (eAxis i 2,eAxis i 3) (eAxis j 2,eAxis j 3)

private theorem c30r_axis_rows_make_the_screen_a_smooth_parameter_without_choosing_a_frame
 (m:ℝ→Matrix Ix4 Ix4 ℝ)(sm:∀i j,ContDiff ℝ ∞ (fun t=>m t i j))
 (h:ℝ→ℝ)(γ:ℝ→Bil)
 (read:∀t,∀i j:Ix4,m t i j=h t/2*(eAxis i 0*eAxis j 1+eAxis i 1*eAxis j 0)+γ t (eAxis i 2,eAxis i 3) (eAxis j 2,eAxis j 3)):
 ContDiff ℝ ∞ h ∧ ∀u v:Ω,ContDiff ℝ ∞ (fun t=>γ t u v):=by
 have hrow(t:ℝ):m t 0 1=h t/2:=by rw [read];simp [eAxis,show ((0,0):Ω)=0 from rfl]
 have heq:h=fun t=>2*m t 0 1:=funext (fun t=>by rw [hrow];ring)
 constructor
 · rw [heq];exact contDiff_const.mul (sm 0 1)
 · intro u v
   let e:Ω:=(1,0);let f:Ω:=(0,1)
   have coord(u:Ω):u=u.1 • e+u.2 • f:=by ext <;>simp [e,f]
   have val(t:ℝ):γ t u v=u.1*(v.1*m t 2 2+v.2*m t 2 3)+u.2*(v.1*m t 3 2+v.2*m t 3 3):=by
    have a:m t 2 2=γ t e e:=by rw [read];simp [e,eAxis]
    have b:m t 2 3=γ t e f:=by rw [read];simp [e,f,eAxis]
    have c:m t 3 2=γ t f e:=by rw [read];simp [e,f,eAxis]
    have d:m t 3 3=γ t f f:=by rw [read];simp [f,eAxis]
    rw [a,b,c,d]
    conv_lhs => rw [coord u,coord v]
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
   rw [show (fun t=>γ t u v)=_ from funext val]
   exact (contDiff_const.mul ((contDiff_const.mul (sm 2 2)).add (contDiff_const.mul (sm 2 3)))).add
    (contDiff_const.mul ((contDiff_const.mul (sm 3 2)).add (contDiff_const.mul (sm 3 3))))

private theorem c30r_the_limit_of_the_actual_frozen_raw_end_is_its_own_static_matrix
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

/-- One comparison room and one set of ellipticity / wall constants for every
member of the genuine signed canonical family, including both endpoints. Its
closed zero-scale value is the actual positive screen at the given angular mark. -/
theorem c30rTod6_one_angular_mark_of_a_genuine_signed_canonical_family_has_one_closed_scale_and_all_weighted_wall_prices_uniform_over_the_entire_physical_parameter
 (g:ℝ→Cov2)(O:Opens E)(y:Ω)(μ ν κ B:ℝ)(mp:0<μ)(np:0<ν)(kp:0<κ)(bp:0≤B)
 (center:c30rTod5LiftArmScreen y∈O)
 (sm:∀s∈Icc (0:ℝ) 1,∀x∈O,∀i j:Ix4,ContDiffAt ℝ ∞ (fun q:ℝ×E=>g q.1 q.2 i j) (s,x))
 (split:∀s∈Icc (0:ℝ) 1,c30rTod6EveryActualCanonicalAxisSplitsIntoItsOwnPositiveNormalScaleAndScreen (g s (c30rTod5LiftArmScreen y))):
 let cr:=(2*κ)⁻¹
 let R:=1+(2*B+2)/cr
 ∃ca>0,let A:=1+(2*B+2)/ca
 ∃δ>0,∃a b C L:ℝ,0<R ∧ 0<A ∧ 0≤a ∧ 0≤b ∧ 0≤C ∧ 0<L ∧
 let φ:=c30rTod5TrueRectangularLogWallClock cr ca (B+1)
 ∀s∈Icc (0:ℝ) 1,∀ε∈Icc (0:ℝ) δ,∀z∈c30rTod5ClosedRectangularPhysicalComparisonBox B R A,
  let G:=c30rTod5NativePositiveRindlerWeightedZoom (g s) μ ν κ (ε,y)
  (c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z)∈O ∧ IsUnit (G z).det ∧ C30RLead14OriginalWeightedReserve G φ z a b C L:=by
 classical
 intro cr R
 let p:=c30rTod5LiftArmScreen y
 let σ:=c30rRulerParameter
 have ss:ContDiff ℝ ∞ σ:=(contDiff_const.add Real.contDiff_sin).div_const 2
 have lift(t:ℝ):σ t∈Icc (0:ℝ) 1:=c30rRulerParameter_range t
 let m:=fun t:ℝ=>g (σ t) p
 have ms(i j:Ix4):ContDiff ℝ ∞ (fun t=>m t i j):=by
  apply contDiff_iff_contDiffAt.mpr;intro t
  let I:ℝ→ℝ×E:=fun u=>(σ u,p)
  change ContDiffAt ℝ ∞ ((fun q:ℝ×E=>g q.1 q.2 i j)∘I) t
  have raw:ContDiffAt ℝ ∞ (fun q:ℝ×E=>g q.1 q.2 i j) (I t):=sm (σ t) (lift t) p center i j
  exact raw.comp t (ss.prodMk contDiff_const).contDiffAt
 have spl(t:ℝ):c30rTod6EveryActualCanonicalAxisSplitsIntoItsOwnPositiveNormalScaleAndScreen (m t):=split (σ t) (lift t)
 choose h γ hp sy po rd using spl
 have reg:=c30r_axis_rows_make_the_screen_a_smooth_parameter_without_choosing_a_frame m ms h γ rd
 let α:=fun t=>h t*μ*ν
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 have ps:ContDiff ℝ ∞ ψ:=(both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1
 let F:Z→E:=fun q=>p+q.1.1 • ψ q.2
 have Fd:ContDiff ℝ ∞ F:=contDiff_const.add ((contDiff_fst.comp contDiff_fst).smul (ps.comp contDiff_snd))
 let O':Set Z:=F ⁻¹' (O:Set E)
 let G:=fun t:ℝ×ℝ=>c30rTod5NativePositiveRindlerWeightedZoom (g (σ t.2)) μ ν κ (t.1,y)
 let tr:Z→ℝ×E:=fun q=>(σ q.1.2,F q)
 have td:ContDiff ℝ ∞ tr:=(ss.comp (contDiff_snd.comp contDiff_fst)).prodMk Fd
 have Γ(i j:Ix4):ContDiffOn ℝ ∞ (fun q:Z=>G q.1 q.2 i j) O':=by
  intro q hq
  have raw(k l:Ix4):ContDiffAt ℝ ∞ (fun u:Z=>g (σ u.1.2) (F u) k l) q:=by
   change ContDiffAt ℝ ∞ ((fun v:ℝ×E=>g v.1 v.2 k l)∘tr) q
   have gg:ContDiffAt ℝ ∞ (fun v:ℝ×E=>g v.1 v.2 k l) (tr q):=sm _ (lift _) _ hq k l
   exact gg.comp q td.contDiffAt
  have jac(k l:Ix4):ContDiff ℝ ∞ (fun u:Z=>normalizedRindlerShapeJacobian ψ u.2 k l):=by
   have col:ContDiff ℝ ∞ (fun z:E=>fderiv ℝ ψ z (eAxis l)):=(ps.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
   exact (axisRead k).contDiff.comp (col.comp contDiff_snd)
  change ContDiffWithinAt ℝ ∞ (fun u:Z=>∑k:Ix4,(∑l:Ix4,normalizedRindlerShapeJacobian ψ u.2 l i*g (σ u.1.2) (F u) l k)*normalizedRindlerShapeJacobian ψ u.2 k j) O' q
  exact (ContDiffAt.sum (fun k _=>(ContDiffAt.sum (fun l _=>(jac l i).contDiffAt.mul (raw l k))).mul (jac k j).contDiffAt)).contDiffWithinAt
 let K:Set ℝ:=Icc (-(Real.pi/2)) (Real.pi/2)
 have first(t:ℝ)(_hx:t∈K)(z:E)(_hz:0<axisRead 1 z):((0,t),z)∈O':=by
  change p+(0:ℝ) • ψ z∈O
  simpa only [zero_smul,add_zero] using center
 have zero(t:ℝ)(_hx:t∈K)(z:E)(_hz:0<axisRead 1 z):G (0,t) z=actualUnequalRindlerStaticFourGram (α t) 1 1 κ (axisRead 1 z) (γ t):=
  c30r_the_limit_of_the_actual_frozen_raw_end_is_its_own_static_matrix (g (σ t)) y (h t) (γ t) (hp t) (sy t) (po t) (rd t) μ ν κ z
 obtain ⟨ca,cp,δ,dp,a,b,C,L,rp,ap,a0,b0,c0,lp,words⟩:=
  c30rTod5_the_same_nondegenerate_material_screen_and_angular_blowup_pay_all_true_ambient_weighted_angle_prices_on_their_actual_rectangular_buffers
   K univ isCompact_Icc isOpen_univ (subset_univ _) α γ B κ bp kp (fun t _=>mul_pos (mul_pos (hp t) mp) np)
   (fun t _=>sy t) (fun t _=>po t) ((reg.1.mul contDiff_const).mul contDiff_const).contDiffOn
   (fun u v=>(reg.2 u v).contDiffOn) G O' (O.isOpen.preimage Fd.continuous) first Γ zero
 refine ⟨ca,cp,δ,dp,a,b,C,L,rp,ap,a0,b0,c0,lp,?_⟩
 intro φ s hs ε he z hz
 obtain ⟨t,ht,es⟩:=c30rRulerParameter_lift s hs
 have v:=words ε he t ht z hz
 change (p+ε • ψ z∈O ∧ IsUnit (c30rTod5NativePositiveRindlerWeightedZoom (g (σ t)) μ ν κ (ε,y) z).det ∧ C30RLead14OriginalWeightedReserve (c30rTod5NativePositiveRindlerWeightedZoom (g (σ t)) μ ν κ (ε,y)) φ z a b C L) at v
 exact es ▸ v
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_one_angular_mark_of_a_genuine_signed_canonical_family_has_one_closed_scale_and_all_weighted_wall_prices_uniform_over_the_entire_physical_parameter
