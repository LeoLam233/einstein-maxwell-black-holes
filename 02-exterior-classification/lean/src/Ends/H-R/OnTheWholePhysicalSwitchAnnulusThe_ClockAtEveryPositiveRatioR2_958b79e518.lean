import C30RSeatEndsTheWholeClosedCanonicalErnstParameterIntervalHasItsJointlyContinuousGenuineUnitRatioExtremeModelAndStrictlyTimelikeNativeTimeColumnEvenWhereTheStationaryAngleStopsR2
namespace EMClassification.C30RSeatEnds
open Set Function Filter Matrix Topology Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Matrix.Norms.Elementwise Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Z" => (ℝ×(ℝ×Ω))
local notation "B₂" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)

/-- The spatial point and the Ernst parameter vary jointly, including
both closed parameter endpoints.  The estimates do not divide by
the length of the stationary angular velocity. -/
theorem the_sharp_static_time_extreme_model_in_the_original_physical_ratio_and_angle_and_its_parameter_is_jointly_smooth_through_every_positive_radius_with_strictly_negative_inverse_time_and_determinant
 (g:Z→B₂)(V W:Z→Ω)(a b ψ Γ:Z→ℝ)(p:Z)(hs:p.1∈Icc (0:ℝ) 1)(rp:0<p.2.1)
 (gm:ContDiffAt ℝ ∞ g p)(vm:ContDiffAt ℝ ∞ V p)(wm:ContDiffAt ℝ ∞ W p)
 (am:ContDiffAt ℝ ∞ a p)(bm:ContDiffAt ℝ ∞ b p)(pm:ContDiffAt ℝ ∞ ψ p)(Γm:ContDiffAt ℝ ∞ Γ p)
 (gp:0<Γ p)(sym:∀u v,g p u v=g p v u)(pos:∀u:Ω,u≠0→0<g p u u):
 let M:Z→Matrix Ix4 Ix4 ℝ:=fun (z:Z)(i j:Ix4)=>originalExtremeSharpHorizonSlot (g z) (Γ z) z.2.1 (W z) (V z) z.1 (a z) (b z) (ψ z) i j
 ContDiffAt ℝ ∞ M p ∧ (M p).det<0 ∧ ((M p)⁻¹) 0 0<0:=by
 intro M
 let r:=fun z:Z=>z.2.1
 have rs:ContDiffAt ℝ ∞ r p:=(contDiff_fst.comp contDiff_snd).contDiffAt
 let s:=fun z:Z=>z.1
 let l:=fun z:Z=>(1-s z)/(1+s z)
 let q:=fun z:Z=>g z (V z) (V z)
 let den:=fun z:Z=>1+l z*q z
 let u:=fun z:Z=>(1+q z+(a z)^2+(b z)^2)/2
 let e:=fun z:Z=>(u z+s z*(1-u z))^2+((s z-1)*ψ z/2)^2
 let H:=fun z:Z=>(e z/den z)^(-(2/3):ℝ)*e z
 let c:=fun z:Z=>l z*(2+l z*q z)/(den z)^2
 have h0:0≤q p:=by
   by_cases h:V p=0
   · simp [q,h]
   · exact (pos _ h).le
 have sl:0<1+s p:=by dsimp only [s];linarith [hs.1]
 have nl:0≤l p:=div_nonneg (sub_nonneg.mpr hs.2) sl.le
 have nd:0<den p:=by dsimp only [den];positivity
 have uu:1/2≤u p:=by dsimp only [u];linarith only [h0,sq_nonneg (a p),sq_nonneg (b p)]
 have us:0<u p+s p*(1-u p):=by
   have L:0≤s p:=hs.1;have U:s p≤1:=hs.2
   nlinarith only [mul_nonneg (sub_nonneg.mpr U) (sub_nonneg.mpr uu),L]
 have de:0<e p:=by dsimp only [e];positivity
 have hp:0<H p:=mul_pos (Real.rpow_pos_of_pos (div_pos de nd) _) de
 have ss:ContDiffAt ℝ ∞ s p:=contDiffAt_fst
 have ls:ContDiffAt ℝ ∞ l p:=(contDiffAt_const.sub ss).div (contDiffAt_const.add ss) sl.ne'
 have qs:ContDiffAt ℝ ∞ q p:=(gm.clm_apply vm).clm_apply vm
 have ds:ContDiffAt ℝ ∞ den p:=contDiffAt_const.add (ls.mul qs)
 have um:ContDiffAt ℝ ∞ u p:=(((contDiffAt_const.add qs).add (am.pow 2)).add (bm.pow 2)).div_const 2
 have em:ContDiffAt ℝ ∞ e p:=((um.add (ss.mul (contDiffAt_const.sub um))).pow 2).add ((((ss.sub contDiffAt_const).mul pm).div_const 2).pow 2)
 have Hm:ContDiffAt ℝ ∞ H p:=((em.div ds nd.ne').rpow_const_of_ne (div_pos de nd).ne').mul em
 have cm:ContDiffAt ℝ ∞ c p:=(ls.mul (contDiffAt_const.add (ls.mul qs))).div (ds.pow 2) (pow_ne_zero _ nd.ne')
 let G:=fun z:Z=>H z • c30rTod5NativeSharpEndScreen (g z) (V z) (l z)
 have slot(z:Z)(v w:Ω):G z v w=H z*(g z v w-c z*(g z (V z) v*g z (V z) w)):=by
   change H z*(c30rTod5NativeSharpEndScreen (g z) (V z) (l z)) v w=_
   simp only [c30rTod5NativeSharpEndScreen,c30rTod5NativeEndRankCoefficient,_root_.sub_apply,ContinuousLinearMap.smulRight_apply,_root_.smul_apply,smul_eq_mul,c,q,den]
 have eq(z:Z)(i j:Ix4):M z i j=actualNHDegenerateStaticTimeModel (G z) (H z*Γ z) (r z) (W z) (originalLinearPhaseReading (eAxis i)) (originalLinearPhaseReading (eAxis j)):=by
   simp only [M,r,originalExtremeSharpHorizonSlot,G,H,e,den,l,s,u,q,c30rTod5NativeSharpEndScreen,c30rTod5NativeEndRankCoefficient,mul_neg,sub_neg_eq_add]
 have mc:ContDiffAt ℝ ∞ M p:=by
   refine contDiffAt_pi.mpr (fun i=>contDiffAt_pi.mpr (fun j=>?_))
   let I:=originalLinearPhaseReading (eAxis i)
   let J:=originalLinearPhaseReading (eAxis j)
   let v:=fun z:Z=>I.2.2+(r z*I.1) • W z
   let w:=fun z:Z=>J.2.2+(r z*J.1) • W z
   have vS:ContDiffAt ℝ ∞ v p:=contDiffAt_const.add ((rs.mul contDiffAt_const).smul wm)
   have wS:ContDiffAt ℝ ∞ w p:=contDiffAt_const.add ((rs.mul contDiffAt_const).smul wm)
   have gm0:ContDiffAt ℝ ∞ (fun z=>G z (v z) (w z)) p:=by
     simp_rw [slot];exact Hm.mul (((gm.clm_apply vS).clm_apply wS).sub (cm.mul (((gm.clm_apply vm).clm_apply vS).mul ((gm.clm_apply vm).clm_apply wS))))
   have sol:ContDiffAt ℝ ∞ (fun z=>(H z*Γ z)*(-(r z)^2*I.1*J.1+I.2.1*J.2.1/(r z)^2)+G z (v z) (w z)) p:=
     ((Hm.mul Γm).mul (((((rs.pow 2).neg.mul contDiffAt_const).mul contDiffAt_const)).add (contDiffAt_const.div (rs.pow 2) (pow_ne_zero _ rp.ne')))).add gm0
   have id:(fun z=>M z i j)=(fun z=>(H z*Γ z)*(-(r z)^2*I.1*J.1+I.2.1*J.2.1/(r z)^2)+G z (v z) (w z)):=by
     funext z;rw [eq];simp [actualNHDegenerateStaticTimeModel,I,J,v,w]
   rw [id];exact sol
 have symG(v w:Ω):G p v w=G p w v:=by rw [slot,slot,sym v w];ring
 obtain ⟨_,dd,area,_⟩:=the_actual_Ernst_rank_one_angular_screen_has_its_exact_two_dimensional_determinant_and_its_own_area_density_in_the_same_real_frame (g p) (V p) sym pos (l p) (H p) nl hp
 have Gd:0<originalSharpAngularGramDet (G p):=by rw [show originalSharpAngularGramDet (G p)=(H p/den p)^2*originalSharpAngularGramDet (g p) from area];positivity
 have id:M p=fun i j=>actualNHDegenerateStaticTimeModel (G p) (H p*Γ p) (r p) (W p) (originalLinearPhaseReading (eAxis i)) (originalLinearPhaseReading (eAxis j)):=funext (fun i=>funext (eq p i))
 obtain ⟨_,det,clock,_⟩:=the_true_static_time_extreme_model_written_in_the_original_four_native_axes_has_its_actual_negative_determinant_and_exact_inverse_clock_square (G p) (W p) (H p*Γ p) (r p) (mul_pos hp gp) rp symG Gd
 refine ⟨mc,id ▸ det,?_⟩
 rw [id,clock];exact neg_neg_of_pos (one_div_pos.mpr (mul_pos (mul_pos hp gp) (sq_pos_of_pos rp)))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_sharp_static_time_extreme_model_in_the_original_physical_ratio_and_angle_and_its_parameter_is_jointly_smooth_through_every_positive_radius_with_strictly_negative_inverse_time_and_determinant
