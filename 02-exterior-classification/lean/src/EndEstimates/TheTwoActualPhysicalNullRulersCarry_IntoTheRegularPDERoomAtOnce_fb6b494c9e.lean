import C30RTod6TheOppositeSignedSpacetimeReflectionCommutesWithBothOriginalNullRulersAndPreservesTheirActualFullMetricPullInEveryFiniteEndRoom
import C30RTod6TheRealClosedPhysicalIntervalIncludingBothEndpointsInheritsUniformReflectedFirstJetPricesByLiftingOnlyTheAnalyticClockAndKeepingEachPhysicalHalfGraphUnchanged

namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Metric TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E"=>SpaceTimeModel
local notation "P"=>(ℝ×SpaceTimeModel)
local notation "par"=>Icc (0:ℝ) 1

/-- The source, the two independent positive ruler changes and the parameter
are held fixed. In particular the physical reader in the positive quadrant
is pulled by exactly the same map as the smooth full signed PDE coefficients. -/
theorem c30rTod6_the_same_original_sharp_family_transports_its_true_joint_closed_endpoint_coefficients_and_whole_signed_reflection_to_both_independent_regular_null_units_of_the_actual_positive_field
 (U:Opens E)(p:E)(pU:p∈U)(p₀:p 0=0)(p₁:p 1=0)(G H:ℝ→Cov2)
 (joint:∀i j:Ix4,ContDiffOn ℝ ∞ (fun w:P=>G (c30rTod6ClosedPhysicalClock w.1) w.2 i j) (Prod.snd ⁻¹' (U:Set E)))
 (rev:∀s∈par,actualGraphFaceMetricPull (G s)=G s)
 (positive:∀s∈par,∀z∈U,0<z 0→0<z 1→G s z=H s z)
 (μ ν:ℝ):
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let O:=F ⁻¹' (U:Set E)
 let B:=fun s=>actualCoordinatePull F (G s)
 IsOpen O ∧ p∈O ∧
 (∀i j:Ix4,ContDiffOn ℝ ∞ (fun w:P=>B (c30rTod6ClosedPhysicalClock w.1) w.2 i j) (Prod.snd ⁻¹' O)) ∧
 ∀s∈par,actualGraphFaceMetricPull (B s)=B s ∧ B s=c30rTod6TrueScaledRegularPull μ ν (G s) ∧
 ∀z∈O,0<F z 0→0<F z 1→B s z=actualCoordinatePull F (H s) z:=by
 intro F O B
 have coord (s:ℝ)(z:E)(i j:Ix4) :
    B s z i j=∑a:Ix4,∑b:Ix4,G s (F z) a b * (F (eAxis i) a) * (F (eAxis j) b):=by
   change actualCoordinatePull F (G s) z i j=_
   rw [actual_coordinatePull_chartB F (G s) z F.differentiableAt i j,F.fderiv,chartB_eval]
   apply Finset.sum_congr rfl
   intro a _
   apply Finset.sum_congr rfl
   intro b _
   ring
 have fix:F p=p:=c30rTod6_true_positive_units_fix_angular_zero μ ν p p₀ p₁
 have inside:p∈O:=by change F p∈U;rw [fix];exact pU
 refine ⟨U.isOpen.preimage F.continuous,inside,?_,?_⟩
 · intro i j
   let Φ:P→P:=fun q=>(q.1,F q.2)
   have fs:ContDiff ℝ ∞ Φ:=contDiff_fst.prodMk (F.contDiff.comp contDiff_snd)
   have rr(k l:Ix4):ContDiffOn ℝ ∞ (fun q:P=>G (c30rTod6ClosedPhysicalClock q.1) (F q.2) k l) (Prod.snd ⁻¹' O):=
     (joint k l).comp fs.contDiffOn (fun _ h=>h)
   have total:ContDiffOn ℝ ∞ (fun w:P=>∑a:Ix4,∑b:Ix4,G (c30rTod6ClosedPhysicalClock w.1) (F w.2) a b*(F (eAxis i) a)*(F (eAxis j) b)) (Prod.snd ⁻¹' O):=
     ContDiffOn.sum (fun a _=>ContDiffOn.sum (fun b _=>((rr a b).mul contDiffOn_const).mul contDiffOn_const))
   exact total.congr (fun w _=>coord _ w.2 i j)
 · intro s hs
   obtain ⟨invar,ident,_⟩:=c30rTod6_the_actual_oppositely_reflected_physical_metric_in_both_original_null_rulers_has_one_unmodified_signed_regular_pullback μ ν (G s) (rev s hs)
   refine ⟨invar,ident,?_⟩
   intro z hz a b
   ext i j
   change actualCoordinatePull F (G s) z i j=actualCoordinatePull F (H s) z i j
   rw [actual_coordinatePull_chartB F (G s) z F.differentiableAt i j,actual_coordinatePull_chartB F (H s) z F.differentiableAt i j,chartB_eval,chartB_eval]
   simp only [positive s hs (F z) hz a b]

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_original_sharp_family_transports_its_true_joint_closed_endpoint_coefficients_and_whole_signed_reflection_to_both_independent_regular_null_units_of_the_actual_positive_field
