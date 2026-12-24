import C30RSeatEndsActualCornerAction
import C30RSeatEndsRindlerTrace
import TOD6_OTHER_END_ACTUAL_A_REAL_SPACELIKE_CUT_CROSSED_WITH_POSITIVE_NORMAL_SPEED_ON_ONE_SHEET_HAS_A_SMOOTH_ACTUAL_ROOT_WHOSE_SIGN_IS_EXACTLY_OPPOSITE_TO_THE_CUT_READING_AT_THE_COMMON_CORNER_R3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section

/-- In the REAL pair of opposite outward axes, a covector with spacelike
kernel reads the two null tangents with opposite strict signs. This needs
neither a chosen orientation of its defining function nor a boost gauge. -/
theorem the_two_opposite_paired_true_outward_corner_nulls_have_opposite_strict_readings_against_every_defining_function_with_spacelike_kernel
    (g:ChartBilinear)(k n:SpaceTimeModel)(L:SpaceTimeModel→L[ℝ]ℝ)
    (sy:∀v w,g v w=g w v)(kk:g k k=0)(nn:g n n=0)(pair:0<g k n)
    (ker:∀w,w≠0→L w=0→0<g w w):L k*L n<0:=by
  have kp:k≠0:=fun h=>by rw [h,map_zero,zero_apply] at pair;exact (lt_irrefl _ pair).elim
  have np:n≠0:=fun h=>by rw [h,map_zero] at pair;exact (lt_irrefl _ pair).elim
  have ak:L k≠0:=fun eq=>by have v:=ker k kp eq;rw [kk] at v;exact (lt_irrefl _ v).elim
  let w:=L n • k-L k • n
  have kw:g k w= -(L k*g k n):=by simp [w,map_sub,map_smul,smul_eq_mul,kk]
  have wz:w≠0:=by
    intro z
    have eq:=kw
    rw [z,map_zero,zero_eq_neg] at eq
    exact (mul_ne_zero ak pair.ne') eq
  have lw:L w=0:=by simp [w,map_sub,map_smul,smul_eq_mul,mul_comm]
  have val:g w w= -2*(L k*L n)*(g k n):=by
    simp only [w,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,kk,nn,sy n k]
    ring
  have sp:=ker w wz lw
  rw [val] at sp
  have h:0< -2*(L k*L n):=(mul_pos_iff_of_pos_right pair).mp sp
  linarith

/-- In (A,y,B) on the given true spacelike zero sheet, write B=b(A,y).
Its A-slope is positive on a whole neighbourhood.  Consequently the
actual product A*B strictly increases along the section at EVERY point
of the positive quadrant or of either open axis. No boundedness of the
logarithmic material height as A*B tends to zero is imposed. -/
theorem opposite_normal_readings_of_the_same_real_corner_zero_equation_produce_its_positive_graph_slope_and_strict_inward_product_radius
    {Y:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y][CompleteSpace Y]
    (F:(ℝ×Y)×ℝ→ℝ)(p:ℝ×Y)(sm:ContDiffAt ℝ ∞ F (p,0))(zero:F (p,0)=0)
    (opposite:fderiv ℝ F (p,0) ((1,0),0)*fderiv ℝ F (p,0) (0,1)<0):
    ∃b:ℝ×Y→ℝ,b p=0 ∧ ContDiffAt ℝ ∞ b p ∧
        (∀ᶠ z in 𝓝 (p,0),F z=0↔z.2=b z.1) ∧
        ∀ᶠ z in 𝓝 p,DifferentiableAt ℝ b z ∧ 0<fderiv ℝ b z (1,0) ∧
          (0≤z.1→0≤b z→(0<z.1 ∨ 0<b z)→0<fderiv ℝ (fun x:ℝ×Y=>x.1*b x) z (1,0)):=by
  let D:=fderiv ℝ F (p,0);let a:=D ((1,0),0);let d:=D (0,1)
  have dn:d≠0:=fun h=>by change a*d<0 at opposite;rw [h,mul_zero] at opposite;exact (lt_irrefl _ opposite).elim
  obtain ⟨b,bp,bs,graph⟩:=
    a_full_smooth_true_transverse_defining_equation_produces_the_exact_native_generator_time_as_a_smooth_germ_over_the_two_actual_screen_coordinates {x|F x=0} p 0 F sm zero dn (Eventually.of_forall fun _=>Iff.rfl)
  let G:=fun x:ℝ×Y=>(x,b x)
  have gp:G p=(p,0):=Prod.ext rfl bp
  have GB:HasFDerivAt G ((ContinuousLinearMap.id ℝ (ℝ×Y)).prod (fderiv ℝ b p)) p:=
    hasFDerivAt_id p |>.prodMk (bs.differentiableAt (by simp)).hasFDerivAt
  have dz:HasFDerivAt (F∘G) (D.comp ((ContinuousLinearMap.id ℝ (ℝ×Y)).prod (fderiv ℝ b p))) p:=
    (show HasFDerivAt F D (G p) from gp.symm ▸ (sm.differentiableAt (by simp)).hasFDerivAt).comp p GB
  have near:Tendsto G (𝓝 p) (𝓝 (p,0)):=gp ▸ GB.continuousAt.tendsto
  have eq:F∘G=ᶠ[𝓝 p](fun _=>0):=by
    filter_upwards [near.eventually graph] with z h;exact h.mpr rfl
  have zz:=dz.congr_of_eventuallyEq eq.symm
  have vd:=DFunLike.congr_fun zz.fderiv ((1,0):ℝ×Y)
  let v:=fderiv ℝ b p (1,0)
  have dec:(((1:ℝ),(0:Y)),v)=((1,0),0)+v • ((0:(ℝ×Y)),(1:ℝ)):=by ext <;> simp
  have z0:a+d*v=0:=by
    have nz:fderiv ℝ (fun _:ℝ×Y=>(0:ℝ)) p=0:=(hasFDerivAt_const (0:ℝ) p).fderiv
    rw [nz] at vd
    change 0=D ((1,0),v) at vd
    rw [dec,map_add,map_smul,smul_eq_mul] at vd
    dsimp only [a,d];linarith
  have vp:0<v:=by
    change a*d<0 at opposite
    have av:a= -(d*v):=by linarith
    rw [av] at opposite
    by_contra bad
    have neg:v≤0:=le_of_not_gt bad
    have prod:d^2*v≤0:=mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) neg
    nlinarith
  have c1:ContDiffAt ℝ 1 b p:=bs.of_le (by simp)
  have ct:ContinuousAt (fun z:ℝ×Y=>fderiv ℝ b z (1,0)) p:=(c1.fderiv_right (m:=0) (by simp)).continuousAt.clm_apply continuousAt_const
  refine ⟨b,bp,bs,graph,?_⟩
  filter_upwards [ct.eventually (Ioi_mem_nhds vp),c1.eventually (by simp)] with z hz nz
  have db:=nz.differentiableAt (by simp)
  refine ⟨db,hz,?_⟩
  intro zp bp' pp
  have h:=hasFDerivAt_fst (𝕜:=ℝ) (p:=z)
  have Dp: fderiv ℝ (fun x:ℝ×Y=>x.1*b x) z (1,0)=b z+z.1*fderiv ℝ b z (1,0):=by
    change (fderiv ℝ ((Prod.fst:ℝ×Y→ℝ)*b) z) (1,0)=_
    rw [(h.mul db.hasFDerivAt).fderiv];simp [smul_eq_mul,add_comm]
  rw [Dp]
  rcases pp with pp|pp
  · exact add_pos_of_nonneg_of_pos bp' (mul_pos pp hz)
  · exact add_pos_of_pos_of_nonneg pp (mul_nonneg zp hz.le)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_two_opposite_paired_true_outward_corner_nulls_have_opposite_strict_readings_against_every_defining_function_with_spacelike_kernel
#print axioms EMClassification.C30RSeatEnds.opposite_normal_readings_of_the_same_real_corner_zero_equation_produce_its_positive_graph_slope_and_strict_inward_product_radius
