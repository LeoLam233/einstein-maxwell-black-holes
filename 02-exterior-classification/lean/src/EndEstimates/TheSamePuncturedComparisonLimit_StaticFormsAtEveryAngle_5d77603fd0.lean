import C30RTod6TheActualPuncturedLimitOnBothPositiveGravityNullRulersProducesItsOwnFullSignedPressureAndLipschitzRoomAtAnyAngularFootWithoutASeamDerivative
namespace EMClassification.C30RSeatEnds
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

private theorem tod6_angular_translation_reads_the_actual_positive_differential
 {Y:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y](f:Y→ℝ)(z x:Y)(h:DifferentiableAt ℝ f (z+x)):
 DifferentiableAt ℝ (fun y=>f (z+y)) x ∧ fderiv ℝ (fun y=>f (z+y)) x=fderiv ℝ f (z+x):=by
 have t:HasFDerivAt (fun y:Y=>z+y) (ContinuousLinearMap.id ℝ Y) x:=(hasFDerivAt_id x).const_add z
 have d:=h.hasFDerivAt.comp x t
 have dd:HasFDerivAt (fun y:Y=>f (z+y)) (fderiv ℝ f (z+x)) x:=by simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using d
 exact ⟨dd.differentiableAt,dd.fderiv⟩

private theorem tod6_odd_half_at_its_material_angular_center_preserves_its_original_interior_lipschitz_price
 (b:V→ℝ)(z:V)(z₀:z 0=0)(r d:ℝ)(rd:r<d)(L:NNReal)(k:ℝ)(kp:0≤k)
 (grad:∀x∈ball z d,0<x 0→DifferentiableAt ℝ b x ∧ ‖fderiv ℝ b x‖≤(L:ℝ))
 (tr:∀x∈ball z d,0<x 0→|b x|≤k*x 0)(zero:∀x:V,x 0=0→b x=0):
 LipschitzOnWith L (actualGraphOddExtension b) (closedBall z r):=by
 let f:V→ℝ:=fun x=>b (z+x)
 have ra(x:V):(z+x) 0=x 0:=by change z 0+x 0=_;rw [z₀,zero_add]
 have db(x:V):dist (z+x) z=dist x 0:=by simp only [dist_eq_norm,add_sub_cancel_left,sub_zero]
 have pos(x:V)(hx:x∈ball (0:V) d)(px:0<x 0):=grad (z+x) (mem_ball.mpr ((db x).trans_lt (mem_ball.mp hx))) ((ra x).symm ▸ px)
 have df(x:V)(hx:x∈ball (0:V) d)(px:0<x 0):DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖≤(L:ℝ):=by
   obtain ⟨smooth,pr⟩:=pos x hx px
   obtain ⟨sm,r⟩:=tod6_angular_translation_reads_the_actual_positive_differential b z x smooth
   exact ⟨sm,by change ‖fderiv ℝ (fun y:V=>b (z+y)) x‖≤_;rw [r];exact pr⟩
 have lip:=c30rTod5_the_original_positive_regular_graphs_slope_and_zero_trace_give_the_same_lipschitz_bound_across_its_reflected_face f r d rd L k kp df
    (fun x hx px=>by have g:=tr (z+x) (mem_ball.mpr ((db x).trans_lt (mem_ball.mp hx))) ((ra x).symm ▸ px);simpa only [f,ra] using g)
    (fun x hx px=>zero (z+x) ((ra x).trans px))
 have rz:actualGraphFaceReflect z=z:=actualGraphFaceReflect_fixes_plane z z₀
 have odd(x:V):actualGraphOddExtension f x=actualGraphOddExtension b (z+x):=by
   unfold actualGraphOddExtension
   rw [ra]
   by_cases h:0≤x 0
   · simp only [h,if_true,f]
   · simp only [h,if_false,f,map_add,rz]
 rw [lipschitzOnWith_iff_dist_le_mul]
 intro x hx y hy
 have back(v:V):z+(v-z)=v:=by abel
 have sub(v:V)(hv:v∈closedBall z r):v-z∈closedBall (0:V) r:=by
   rw [mem_closedBall,dist_zero_right]
   simpa only [dist_eq_norm] using mem_closedBall.mp hv
 have read:=lip.dist_le_mul (x-z) (sub x hx) (y-z) (sub y hy)
 rw [odd,odd,back,back,dist_sub_right] at read
 exact read

/-- Local reflection on one and the same measured positive half. Only the
scalar pressure of the literal trapped conormal is used at the seam, not a
coordinate-by-coordinate exact identification of a normal form on a new chart
at every nearby angle. -/
theorem c30rTod6_the_true_finite_punctured_solution_accepts_the_pressure_of_its_trapped_original_normal_jets_directly_on_the_actual_angular_open_room
 (G:ℝ→Cov2)(U:Set (ℝ×E))(s:ℝ)(det:∀y∈U,(G y.1 y.2).det<0)
 (b:V→ℝ)(z:V)(z0:z 0=0)(r d:ℝ)(rp:0<r)(rd:r<d)(L:NNReal)(k m δ:ℝ)(kn:0≤k)(mp:0<m)(dp:0<δ)
 (refl:actualGraphFaceMetricPull (G s)=G s)(zero:∀x:V,x 0=0→b x=0)
 (smooth:ContDiffOn ℝ ∞ b (ball z d∩actualGraphFaceHalf))
 (grad:∀x∈ball z d,0<x 0→‖fderiv ℝ b x‖≤(L:ℝ) ∧ m≤actualGraphNativeFullJetPressure (G s) (actualGraphFullJetDisplay b x))
 (trace:∀x∈ball z d,0<x 0→|b x|≤k*x 0)
 (tube:∀x∈ball z r,∀h:ℝ,|h|≤k*|x 0|→(s,actualAxisRepack.symm (h,x))∈U)
 (axisTime:∀q∈ball z r,q 0=0→G s (actualAxisRepack.symm (0,q)) 0 0<0)
 (reserve:∀q∈ball z r,q 0=0→∀v:V→ℝ,(∀ᶠ y in 𝓝 q,|v y|≤k*|y 0|)→
   δ≤actualGraphNativeFullJetPressure (G s) (actualGraphFullJetDisplay v q))
 (half:∀φ:V→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→tsupport φ⊆ball z d∩actualGraphFaceHalf→
   (∫x,stationaryGraphWeakIntegrand (fun x i=>actualGraphVerticalFrozenJetFlux (G s) i.succ (actualGraphFullJetDisplay b x))
       (actualGraphVerticalOriginalLowerSource (G s)∘actualGraphFullJetDisplay b) φ x)=0):
 let m₁:=min m δ
 let C:=max (L:ℝ) k
 0<m₁ ∧ ∃e:C30RTod6ActualFiniteComparisonHalfGraph G U z r m₁ C L,e.s=s ∧ e.b=b:=by
 intro m₁ C
 let R:=actualGraphFaceReflect
 let u:=actualGraphOddExtension b
 let P:=closedBall z (r/2)
 have po:IsOpen actualGraphFaceHalf:=isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 0)
 have df(x:V)(hx:x∈ball z d)(xp:0<x 0):DifferentiableAt ℝ b x:=(smooth.contDiffAt ((isOpen_ball.inter po).mem_nhds ⟨hx,xp⟩)).differentiableAt (by simp)
 have incl:ball z r⊆ball z d:=ball_subset_ball rd.le
 have sb: P ⊆ ball z r:=closedBall_subset_ball (half_lt_self rp)
 have fix:R z=z:=actualGraphFaceReflect_fixes_plane z z0
 have iso(x:V):dist (R x) z=dist x z:=by
   calc _=dist (R x) (R z):=congrArg (dist (R x)) fix.symm
        _=_:=R.isometry.dist_eq x z
 have invB:MapsTo R (ball z r) (ball z r):=fun x hx=>mem_ball.mpr ((iso x).trans_lt (mem_ball.mp hx))
 have invP:MapsTo R P P:=fun x hx=>mem_closedBall.mpr ((iso x).trans_le (mem_closedBall.mp hx))
 have lip:=tod6_odd_half_at_its_material_angular_center_preserves_its_original_interior_lipschitz_price b z z0 r d rd L k kn (fun x hx h=>⟨df x hx h,(grad x hx h).1⟩) trace zero
 have trap(x:V)(hx:x∈ball z r):|u x|≤k*|x 0|:=by
   rcases lt_trichotomy (x 0) 0 with h|h|h
   · have pos:0<(R x) 0:=by rw [actualGraphFaceReflect_normal];exact neg_pos.mpr h
     have val:=trace (R x) (incl (invB hx)) pos
     simpa only [u,actualGraphOddExtension,if_neg (not_le.mpr h),abs_neg,R,actualGraphFaceReflect_normal,abs_of_neg h] using val
   · simp only [u,actualGraphOddExtension,h,le_refl,if_true,zero x h,abs_zero,mul_zero]
   · simpa only [u,actualGraphOddExtension,if_pos h.le,abs_of_pos h] using trace x (incl hx) h
 have event(x:V)(hx:x∈ball z r):(s,actualGraphFaceJetSpacetime (actualGraphOddJet b x))∈U:=tube x hx (u x) (trap x hx)
 have mpos:0<m₁:=lt_min mp dp
 have det₀(x:V)(hx:x∈P):IsUnit ((G s) (actualGraphFaceJetSpacetime (actualGraphOddJet b x))).det:=isUnit_iff_ne_zero.mpr (det _ (event x (sb hx))).ne
 have plus(x:V)(hx:x∈P)(xp:0<x 0):‖(actualGraphFullJetDisplay b x).2.2‖≤C ∧ m₁≤actualGraphFaceJetPressure (G s) (actualGraphFullJetDisplay b x):=by
   obtain ⟨l,p⟩:=grad x (incl (sb hx)) xp
   change ‖horizonWrittenDualVector (fderiv ℝ b x)‖≤_ ∧ _
   rw [horizon_written_dual_vector_norm]
   exact ⟨l.trans (le_max_left _ _),(min_le_left _ _).trans p⟩
 have face(x:V)(hx:x∈P)(x0:x 0=0):‖(actualGraphFullJetDisplay u x).2.2‖≤C ∧ m₁≤actualGraphFaceJetPressure (G s) (actualGraphFullJetDisplay u x):=by
   have nb:∀ᶠ y in 𝓝 x,|u y|≤k*|y 0|:=by
     filter_upwards [isOpen_ball.mem_nhds (sb hx)] with y hy
     exact trap y hy
   obtain ⟨_,daxis⟩:=c30rTod5_the_actual_odd_regular_faces_own_linear_trapping_pays_its_actual_written_slope_at_the_original_zero_plane u x x0 k kn nb
   have norm:‖fderiv ℝ u x‖≤k:=(fderiv ℝ u x).opNorm_le_bound kn (fun v=>(daxis v).trans (mul_le_mul_of_nonneg_left (actualNewton_coordinate_abs_le_norm v 0) kn))
   have low:=reserve x (sb hx) x0 u nb
   change ‖horizonWrittenDualVector (fderiv ℝ u x)‖≤_ ∧ _
   rw [horizon_written_dual_vector_norm]
   exact ⟨norm.trans (le_max_right _ _),(min_le_right _ _).trans low⟩
 have all:=c30rTod5_the_actual_positive_finite_half_and_its_true_trace_jet_give_the_same_two_prices_everywhere_on_its_signed_odd_graph
   (G s) P invP b zero (fun x hx hp=>df x (incl (sb hx)) hp) refl m₁ C det₀ plus face
 have plane(x:V)(hx:x∈ball z (r/4))(x0:x 0=0):(s,actualAxisRepack.symm (0,x))∈U ∧ G s (actualAxisRepack.symm (0,x)) 0 0<0:=by
   have xb:x∈ball z r:=ball_subset_ball (by linarith only [rp]) hx
   exact ⟨tube x xb 0 (by simp [x0]),axisTime x xb x0⟩
 let e:C30RTod6ActualFiniteComparisonHalfGraph G U z r m₁ C L:=
   {s:=s,b:=b,refl:=refl,trace:=zero,posSmooth:=smooth.mono (fun _ h=>⟨incl h.1,h.2⟩),plane:=plane,lips:=lip,event:=event,price:=all,
    half:=fun φ hφ cφ h=>half φ hφ cφ (h.trans (fun _ x=>⟨incl x.1,x.2⟩))}
 exact ⟨mpos,e,rfl,rfl⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_true_finite_punctured_solution_accepts_the_pressure_of_its_trapped_original_normal_jets_directly_on_the_actual_angular_open_room
