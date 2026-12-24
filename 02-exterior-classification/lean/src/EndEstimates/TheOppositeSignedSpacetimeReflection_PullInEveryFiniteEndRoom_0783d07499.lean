import C30RTod6UnequalPositiveUnits
import TOD4_GRAPH_FACE_ACTUAL_SAME_INDUCED_METRIC_REFLECTION
import integration_tod3.StationaryActualAffineChartTensor

namespace EMClassification.C30RSeatEnds
open Set Function Tod4 Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "J" => actualFaceReflectLinear
local notation "S" => actualGraphFaceMetricSign

theorem c30rTod6_both_actual_null_rulers_commute_with_the_physical_opposite_spacetime_reflection
 (μ ν:ℝ)(q:E):c30rTod6PhysicalNullRelabel μ ν (J q)=J (c30rTod6PhysicalNullRelabel μ ν q):=by
 let F:=c30rTod6PhysicalNullRelabel μ ν
 have reading(v:E):F v 0=(v 0+v 1)*μ ∧ F v 1=(v 1-v 0)*ν ∧ F v 2=v 2 ∧ F v 3=v 3:=by
   refine ⟨?_,?_,?_,?_⟩ <;> simp [F,c30rTod6PhysicalNullRelabel,ContinuousLinearMap.smulRight_apply,eAxis,axisRead] <;> ring
 change F (J q)=J (F q)
 apply PiLp.ext;intro i;rw [actualFaceReflectLinear_slot]
 fin_cases i
 · change F (J q) 0=S 0*F q 0
   rw [(reading (J q)).1,(reading q).1,actualFaceReflectLinear_slot,actualFaceReflectLinear_slot]
   change ((-1)*q 0+(-1)*q 1)*μ=(-1)*((q 0+q 1)*μ)
   ring
 · change F (J q) 1=S 1*F q 1
   rw [(reading (J q)).2.1,(reading q).2.1,actualFaceReflectLinear_slot,actualFaceReflectLinear_slot]
   change ((-1)*q 1-(-1)*q 0)*ν=(-1)*((q 1-q 0)*ν)
   ring
 · change F (J q) 2=S 2*F q 2
   rw [(reading (J q)).2.2.1,(reading q).2.2.1,actualFaceReflectLinear_slot]
 · change F (J q) 3=S 3*F q 3
   rw [(reading (J q)).2.2.2,(reading q).2.2.2,actualFaceReflectLinear_slot]

/-- The exact same physical opposite reflection works after changing either
null ruler, for the actual Jacobian read of the whole signed metric on
the entire chart. In particular the unequal ordinary and mixed rulers
do not need different odd reflection laws. -/
theorem c30rTod6_the_actual_oppositely_reflected_physical_metric_in_both_original_null_rulers_has_one_unmodified_signed_regular_pullback
 (μ ν:ℝ)(G:Cov2)(orig:actualGraphFaceMetricPull G=G):
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let B:=actualCoordinatePull F G
 actualGraphFaceMetricPull B=B ∧ B=c30rTod6TrueScaledRegularPull μ ν G ∧
 ∀z u v:E,chartB B (J z) (J u) (J v)=chartB B z u v:=by
 intro F B
 have basis(i:Ix4):actualFaceAmbientAxis i=eAxis i:=by
   apply PiLp.ext;intro k;exact actualFaceAmbientAxis_read i k
 have axis(i:Ix4):J (eAxis i)=S i • eAxis i:=by simpa only [basis] using actualFaceReflectLinear_axis i
 have compose(q:E):F (J q)=J (F q):=c30rTod6_both_actual_null_rulers_commute_with_the_physical_opposite_spacetime_reflection μ ν q
 have raw(q:E)(i k:Ix4):B q i k=chartB G (F q) (F (eAxis i)) (F (eAxis k)):=by
   change actualCoordinatePull F G q i k=_
   rw [actual_coordinatePull_chartB F G q F.differentiableAt i k,F.fderiv]
 have same:B=c30rTod6TrueScaledRegularPull μ ν G:=by
   funext q i k;exact raw q i k
 have sym:actualGraphFaceMetricPull B=B:=by
   funext z i k
   change S i*S k*B (actualGraphSpacetimeFaceReflect z) i k=B z i k
   rw [←actualFaceReflectLinear_reads_same,raw,raw,compose]
   have eq:=actualFace_ambient_reflection_metric_all_slots G orig (F z) (F (eAxis i)) (F (eAxis k))
   rw [←compose (eAxis i),←compose (eAxis k),axis i,axis k] at eq
   simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul] at eq
   calc _=S k*(S i*(chartB G (J (F z)) (F (eAxis i)) (F (eAxis k)))):=by ring
        _=_:=by convert eq using 1 <;> ring
 exact ⟨sym,same,actualFace_ambient_reflection_metric_all_slots B sym⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_both_actual_null_rulers_commute_with_the_physical_opposite_spacetime_reflection
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_oppositely_reflected_physical_metric_in_both_original_null_rulers_has_one_unmodified_signed_regular_pullback
