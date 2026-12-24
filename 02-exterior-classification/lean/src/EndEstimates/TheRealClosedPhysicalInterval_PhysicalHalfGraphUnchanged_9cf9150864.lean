import C30RTod6OneActualBufferedReflectedFamilyOfPositiveGravityLimitGraphsHasOneHolderExponentAndPriceForEveryTrueFirstJetAcrossTheEntireSameRegularRimBall

namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E"=>SpaceTimeModel
local notation "V"=>SpaceModel

/-- A smooth clock covering the closed deformation interval and a continuous
section. The latter is used solely to locate an analytic parameter window. -/
def c30rTod6ClosedPhysicalClock (t:ℝ):ℝ:=(Real.sin t+1)/2
def c30rTod6LiftAClosedPhysicalParameter (s:ℝ):ℝ:=Real.arcsin (2*s-1)

theorem c30rTod6_the_actual_closed_deformation_parameter_has_a_continuous_exact_lift_through_one_smooth_open_real_clock:
 ContDiff ℝ ∞ c30rTod6ClosedPhysicalClock ∧
 (∀u,c30rTod6ClosedPhysicalClock u∈Icc (0:ℝ) 1) ∧
 Continuous c30rTod6LiftAClosedPhysicalParameter ∧
 (∀s∈Icc (0:ℝ) 1,c30rTod6ClosedPhysicalClock (c30rTod6LiftAClosedPhysicalParameter s)=s):=by
 refine ⟨(Real.contDiff_sin.add contDiff_const).div_const 2,?_,Real.continuous_arcsin.comp ((continuous_const.mul continuous_id).sub continuous_const),?_⟩
 · intro u
   have l:=Real.neg_one_le_sin u
   have h:=Real.sin_le_one u
   constructor <;> dsimp [c30rTod6ClosedPhysicalClock] <;> linarith
 · intro s h
   change (Real.sin (Real.arcsin (2*s-1))+1)/2=s
   rw [Real.sin_arcsin (by linarith only [h.1]) (by linarith only [h.2])];ring

private def liftTheSameActualGraph {G:ℝ→Cov2}{U:Set (ℝ×E)}{z:V}{d m m₀:ℝ}{K:NNReal}
 (e:C30RTod6ActualFiniteComparisonHalfGraph G U z d m m₀ K)(v:ℝ)(hv:c30rTod6ClosedPhysicalClock v=e.s):
 C30RTod6ActualFiniteComparisonHalfGraph (G∘c30rTod6ClosedPhysicalClock)
  ((fun q:ℝ×E=>(c30rTod6ClosedPhysicalClock q.1,q.2)) ⁻¹' U) z d m m₀ K where
 s:=v
 b:=e.b
 refl:=by change actualGraphFaceMetricPull (G (c30rTod6ClosedPhysicalClock v))=G (c30rTod6ClosedPhysicalClock v);rw [hv];exact e.refl
 trace:=e.trace
 posSmooth:=e.posSmooth
 plane:=by
   intro x hx x0
   change (c30rTod6ClosedPhysicalClock v,actualAxisRepack.symm (0,x))∈U ∧ G (c30rTod6ClosedPhysicalClock v) (actualAxisRepack.symm (0,x)) 0 0<0
   rw [hv];exact e.plane x hx x0
 lips:=e.lips
 event:=by
   intro x hx
   change (c30rTod6ClosedPhysicalClock v,actualGraphFaceJetSpacetime (actualGraphOddJet e.b x))∈U
   rw [hv];exact e.event x hx
 price:=by intro x hx; simpa only [Function.comp_apply,hv] using e.price x hx
 half:=by intro φ sm cp sup;simpa only [Function.comp_apply,hv] using e.half φ sm cp sup

/-- The closed-endpoint estimate uses the same graph, events, pressure, tilted
equation and lower source. No extension of a physical field beyond s=0,1, or
equality of the new analytic parameter with the physical s, is an assumption. -/
theorem c30rTod6_the_true_closed_deformation_interval_owns_one_reflected_gradient_Holder_price_near_each_physical_parameter_via_its_true_continuous_lift_without_relabeling_any_of_the_fillings_or_their_observers
 {I:Type*}(G:ℝ→Cov2)(U:Set (ℝ×E))
 (openLift:IsOpen ((fun q:ℝ×E=>(c30rTod6ClosedPhysicalClock q.1,q.2)) ⁻¹' U))
 (gS:∀k l,ContDiffOn ℝ ∞ (fun q:ℝ×E=>G (c30rTod6ClosedPhysicalClock q.1) q.2 k l)
     ((fun q:ℝ×E=>(c30rTod6ClosedPhysicalClock q.1,q.2)) ⁻¹' U))
 (gN:∀q∈U,q.1∈Icc (0:ℝ) 1→(G q.1 q.2).det<0)(gY:∀q∈U,q.1∈Icc (0:ℝ) 1→(G q.1 q.2).transpose=G q.1 q.2)
 (gLor:∀q∈U,q.1∈Icc (0:ℝ) 1→∃A:E≃L[ℝ]E,∀u v,actualFillingPair4 (G q.1 q.2) u v=graphMinkowskiPair (A u) (A v))
 (c:ℝ)(cc:c∈Icc (0:ℝ) 1)(z:V)(z0:z 0=0)(ev:(c,actualAxisRepack.symm (0,z))∈U)
 (time:G c (actualAxisRepack.symm (0,z)) 0 0<0)(d m M:ℝ)(dp:0<d)(mp:0<m)(K:NNReal):
 ∃r>0,∃R>0,∀a:I→C30RTod6ActualFiniteComparisonHalfGraph G U z d m M K,
 (∀i,(a i).s∈closedBall c r∩Icc (0:ℝ) 1)→∃α C:ℝ,0<α ∧ α<1 ∧ 0≤C ∧
 ∀i,ActualGraphLocalScalarHolderBound (ball z R) α C (actualGraphOddExtension (a i).b) ∧
      ∀k:Ix3,ActualGraphLocalScalarHolderBound (ball z R) α C (chartDirectional (endUnitAxis k) (actualGraphOddExtension (a i).b)):=by
 obtain ⟨_,into,back,identity⟩:=c30rTod6_the_actual_closed_deformation_parameter_has_a_continuous_exact_lift_through_one_smooth_open_real_clock
 let τ:=c30rTod6ClosedPhysicalClock
 let β:=c30rTod6LiftAClosedPhysicalParameter
 let F:ℝ×E→ℝ×E:=fun q=>(τ q.1,q.2)
 let B:ℝ→Cov2:=G∘τ
 have same:τ (β c)=c:=identity c cc
 have x:(β c,actualAxisRepack.symm (0,z))∈F ⁻¹' U:=by change (τ (β c),_)∈U;rw [same];exact ev
 have nt:B (β c) (actualAxisRepack.symm (0,z)) 0 0<0:=by change G (τ (β c)) _ 0 0<0;rw [same];exact time
 obtain ⟨h,hp,R,Rp,estimate⟩:=
   c30rTod6_all_actual_finite_comparison_limits_in_one_parameter_window_have_one_Holder_price_for_their_three_true_derivatives_across_the_same_regular_seam (I:=I)
    B (F ⁻¹' U) openLift gS (fun q h=>gN (F q) h (into q.1)) (fun q h=>gY (F q) h (into q.1))
    (fun q h=>gLor (F q) h (into q.1)) (β c) z z0 x nt d m M dp mp K
 let N:=β ⁻¹' ball (β c) h
 have nb:c∈N:=mem_ball_self hp
 obtain ⟨r,rp,sub⟩:=Metric.isOpen_iff.mp (show IsOpen N from isOpen_ball.preimage back) c nb
 refine ⟨r/2,by positivity,R,Rp,?_⟩
 intro a ha
 let b:=fun i=>liftTheSameActualGraph (a i) (β (a i).s) (identity _ (ha i).2)
 apply estimate b
 intro i
 have hz:(a i).s∈ball c r:=closedBall_subset_ball (show r/2<r by linarith only [rp]) (ha i).1
 exact ball_subset_closedBall (sub hz)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_closed_deformation_parameter_has_a_continuous_exact_lift_through_one_smooth_open_real_clock
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_true_closed_deformation_interval_owns_one_reflected_gradient_Holder_price_near_each_physical_parameter_via_its_true_continuous_lift_without_relabeling_any_of_the_fillings_or_their_observers
