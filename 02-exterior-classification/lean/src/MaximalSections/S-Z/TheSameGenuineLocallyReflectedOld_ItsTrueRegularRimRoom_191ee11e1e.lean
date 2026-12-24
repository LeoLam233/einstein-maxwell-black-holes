import C30RTod5TheOriginalLocalReflectedWeakGraphKeepsItsWholeJetInOnePhysicalChamberAndBecomesC2WithoutReplacingItsActualHalfGraphR3
import TOD4_TOD5_GRAPH_ACTUAL_THE_C1_TILTED_LIMIT_OF_THE_SAME_PHYSICAL_WEAK_LAW_IS_SMOOTH_WITH_ITS_CLASSICAL_EQUATION_R4

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- Close the old physical finite-face regularity on that very odd
graph. The output keeps the original nonstationary flux and source
in the entire smaller open normal room, not only on the positive side. -/
theorem c30rTod5_the_actual_old_reflected_weak_solution_is_smooth_and_its_actual_nonstationary_maximal_equation_holds_at_the_same_true_face
    (u:SpaceModel→ℝ)(z:SpaceModel)(d e:ℝ)(dp:0<d)(ep:0<e)
    (L:NNReal)(lip:LipschitzOnWith L u (closedBall z d))
    (F:Ix3→ActualGraphFullJet→ℝ)(S:ActualGraphFullJet→ℝ)
    (K O:Set ActualGraphFullJet)(Kc:IsCompact K)(Kcv:Convex ℝ K)(Oo:IsOpen O)(KO:K⊆O)
    (jK:∀x∈closedBall z (d/2),actualGraphFullJetDisplay u x∈K)
    (fC:∀i,ContDiffOn ℝ ∞ (F i) O)(sC:ContDiffOn ℝ ∞ S O)
    (ell:∀a∈O,∀v:SpaceModel,e*‖v‖^2≤∑i:Ix3,
        (∑j:Ix3,fderiv ℝ (F i) a (0,0,endUnitAxis j)*v j)*v i)
    (sym:∀a∈O,∀i j,fderiv ℝ (F i) a (0,0,endUnitAxis j)=fderiv ℝ (F j) a (0,0,endUnitAxis i))
    (hF:∀i,IntegrableOn (fun x=>F i (actualGraphFullJetDisplay u x)) (closedBall z (d/2)) volume)
    (hS:IntegrableOn (fun x=>S (actualGraphFullJetDisplay u x)) (closedBall z (d/2)) volume)
    (weak:∀φ:SpaceModel→ℝ,ContDiff ℝ ∞ φ→tsupport φ⊆ball z (d/2)→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>F i (actualGraphFullJetDisplay u y))
        (fun y=>S (actualGraphFullJetDisplay u y)) φ x)=0):
    ∃ r>0,ContDiffOn ℝ ∞ u (ball z r) ∧
      ∀x∈ball z r,actualGraphTiltedWrittenJetResidual F S (actualGraphFullJetDisplay u x)
        (graphCoreHessian u x)=0:=by
  obtain ⟨ρ,ρp,CC⟩:=
    c30rTod5_the_actual_local_reflected_maximal_weak_solution_keeps_its_own_jet_in_the_physical_convex_chamber_and_is_C2_on_a_smaller_true_room
      u z d e dp ep L lip F S K O Kc Kcv Oo KO jK fC sC ell sym hF hS weak
  let r:=min ρ (d/2)
  have rp:0<r:=lt_min ρp (half_pos dp)
  let U:Opens SpaceModel:=actualGraphAffineBall z r
  have h:ContDiffOn ℝ 1 u U:=(CC.mono (ball_subset_ball (min_le_left _ _))).of_le (by norm_num)
  have incl:(U:Set SpaceModel)⊆ball z (d/2):=ball_subset_ball (min_le_right _ _)
  have go:MapsTo (actualGraphFullJetDisplay u) U O:=
    fun x hx=>KO (jK x (ball_subset_closedBall (incl hx)))
  have law:∀φ:SpaceModel→ℝ,SmoothLocalTest U φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>F i (actualGraphFullJetDisplay u y))
        (fun y=>S (actualGraphFullJetDisplay u y)) φ x)=0:=
    fun φ φt=>weak φ φt.1 (φt.2.2.trans incl)
  obtain ⟨q,law⟩:=
    actualGraph_same_admissible_C1_weak_tilted_limit_is_smooth_and_keeps_the_actual_classical_equation
      U O Oo u h F S fC sC go e ep ell sym law
  exact ⟨r,rp,q,law⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_old_reflected_weak_solution_is_smooth_and_its_actual_nonstationary_maximal_equation_holds_at_the_same_true_face
