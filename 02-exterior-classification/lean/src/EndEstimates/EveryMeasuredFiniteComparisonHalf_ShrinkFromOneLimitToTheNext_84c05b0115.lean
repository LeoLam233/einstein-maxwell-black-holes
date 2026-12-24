import C30RTod5TheSameActualOddFiniteOldGraphIsSmoothAndMaximalInItsOwnSignedLorentzRoomFromItsTruePositiveHalfAndOriginalJetReserve

namespace EMClassification.C30RSeatEnds
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryRicci
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

/-- Individual local smoothness radii of physical limits need not be uniform.
Apply the true weak reflection at every seam point of a preassigned small
ball and use the unchanged positive graph or its reflection off the seam.
This gives smoothness on that entire ball for *every* member. It is the
domain used by the common interior first-derivative estimate. -/
theorem c30rTod6_each_genuine_finite_comparison_half_graph_is_smooth_on_the_same_entire_signed_spatial_ball_from_its_positive_weak_law_and_measured_jet
 (G:Cov2)(W:Set E)(Wo:IsOpen W)(gC:∀i j,ContDiffOn ℝ ∞ (fun p=>G p i j) W)
 (gd:∀p∈W,(G p).det<0)(gs:∀p∈W,(G p).transpose=G p)
 (lor:∀p∈W,∃J:E≃L[ℝ]E,∀a b,actualFillingPair4 (G p) a b=graphMinkowskiPair (J a) (J b))
 (refl:actualGraphFaceMetricPull G=G)(b:V→ℝ)(z:V)(z0:z 0=0)(bz:∀x,x 0=0→b x=0)
 (d μ A:ℝ)(dp:0<d)(mp:0<μ)(L:NNReal)(hs:ContDiffOn ℝ ∞ b (ball z d∩actualGraphFaceHalf)):
 let u:=actualGraphOddExtension b
 (∀x∈ball z (d/4),x 0=0→actualAxisRepack.symm (0,x)∈W ∧ G (actualAxisRepack.symm (0,x)) 0 0<0)→
 LipschitzOnWith L u (closedBall z d)→
 (∀x∈ball z d,actualGraphFaceJetSpacetime (actualGraphOddJet b x)∈W)→
 (∀x∈closedBall z (d/2),‖(actualGraphFullJetDisplay u x).2.2‖≤A ∧ μ≤actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay u x))→
 (∀φ:V→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→tsupport φ⊆ball z d∩actualGraphFaceHalf→
   (∫x,stationaryGraphWeakIntegrand
     (fun x i=>actualGraphVerticalFrozenJetFlux G i.succ (actualGraphFullJetDisplay b x))
     (actualGraphVerticalOriginalLowerSource G∘actualGraphFullJetDisplay b) φ x)=0)→
 ContDiffOn ℝ ∞ u (ball z (d/4)):=by
 intro u plane lip inW bd half
 let R:=actualGraphFaceReflect
 have po:IsOpen actualGraphFaceHalf:=isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 0)
 have no:IsOpen {x:V|x 0<0}:=isOpen_lt (PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 0) continuous_const
 have zR:R z=z:=actualGraphFaceReflect_fixes_plane z z0
 have zd(x:V):dist (R x) z=dist x z:=by
   calc _=dist (R x) (R z):=congrArg (dist (R x)) zR.symm
        _=_:=R.isometry.dist_eq x z
 intro x hx
 have h0:=mem_ball.mp hx
 have xb:x∈ball z d:=mem_ball.mpr (by linarith only [dp,h0])
 rcases lt_trichotomy (x 0) 0 with neg|seam|pos
 · have rp:0<R x 0:=by rw [actualGraphFaceReflect_normal];exact neg_pos.mpr neg
   have rb:R x∈ball z d:=mem_ball.mpr ((zd x).symm ▸ mem_ball.mp xb)
   have rc:ContDiffAt ℝ ∞ (fun t:V=>R t) x:=R.toLinearIsometry.toContinuousLinearMap.contDiff.contDiffAt
   have smooth:ContDiffAt ℝ ∞ (fun t:V=> -b (R t)) x:=((hs.contDiffAt ((isOpen_ball.inter po).mem_nhds ⟨rb,rp⟩)).comp x rc).neg
   have eq:u=ᶠ[𝓝 x](fun t:V=> -b (R t)):=(no.eventually_mem neg).mono (fun y hy=>ite_eq_right (not_le.mpr hy))
   exact (smooth.congr_of_eventuallyEq eq).contDiffWithinAt
 · let a:=d/4
   have ap:0<a:=by dsimp [a];positivity
   have incl:ball x a⊆ball z d:=by
     intro y hy;have t:=dist_triangle y x z;have e:=mem_ball.mp hy
     apply mem_ball.mpr;dsimp [a] at e;linarith only [t,e,h0,dp]
   have cl:closedBall x a⊆closedBall z d:=by
     intro y hy;have t:=dist_triangle y x z;have e:=mem_closedBall.mp hy
     apply mem_closedBall.mpr;dsimp [a] at e;linarith only [t,e,h0,dp]
   have sm:closedBall x (a/2)⊆closedBall z (d/2):=by
     intro y hy;have t:=dist_triangle y x z;have e:=mem_closedBall.mp hy
     apply mem_closedBall.mpr;dsimp [a] at e;linarith only [t,e,h0,dp]
   have posIncl:ball x a∩actualGraphFaceHalf⊆ball z d∩actualGraphFaceHalf:=fun _ h=>⟨incl h.1,h.2⟩
   obtain ⟨qw,qt⟩:=plane x hx seam
   obtain ⟨rad,rp,us,_,_⟩:=c30rTod5_the_same_positive_physical_old_graph_extends_smoothly_and_satisfies_its_true_nonstationary_maximal_equation_in_the_actual_signed_room
     G W Wo gC gd gs lor refl b x seam bz qw qt a μ A ap mp L (hs.mono posIncl)
     (lip.mono cl) (fun y yb=>inW y (incl yb)) (fun y yb=>bd y (sm yb))
     (fun φ cs cφ supp=>half φ cs cφ (supp.trans posIncl))
   exact (us.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self rp))).contDiffWithinAt
 · have smooth:ContDiffAt ℝ ∞ b x:=hs.contDiffAt ((isOpen_ball.inter po).mem_nhds ⟨xb,pos⟩)
   have eq:u=ᶠ[𝓝 x] b:=(po.eventually_mem pos).mono (fun y hy=>ite_eq_left (le_of_lt (show 0<y 0 from hy)))
   exact (smooth.congr_of_eventuallyEq eq).contDiffWithinAt

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_each_genuine_finite_comparison_half_graph_is_smooth_on_the_same_entire_signed_spatial_ball_from_its_positive_weak_law_and_measured_jet
