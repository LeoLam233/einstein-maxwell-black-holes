import C30RTod6UnequalPositiveUnits
import C30RSeatEndsTheSameSignedStationaryGeneratorOnEachPhysicalDoubleNormalPatchRetainsBothExplicitOldBoostLegsAndItsOwnOriginalSmoothAngularVelocityR2

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix ClassificationInput Tod4 Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => ℝ × ℝ
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

def c30rTod6TrueRegularBoostField (κ:ℝ)(v:Ω)(z:E):E:=
 (κ*z 1) • eAxis 0 + (κ*z 0) • eAxis 1 + v.1 • eAxis 2 + v.2 • eAxis 3

private theorem tod6_exact_relabel_of_the_regular_boost (μ ν κ:ℝ)(v:Ω)(z:E):
 let F:=c30rTod6PhysicalNullRelabel μ ν
 F (c30rTod6TrueRegularBoostField κ v z)=originalErnstAngularCoordinateLift (κ*(F z 0)) (-(κ*(F z 1))) v:=by
 intro F; apply PiLp.ext;intro i;fin_cases i <;>
  simp [F,c30rTod6PhysicalNullRelabel,c30rTod6TrueRegularBoostField,originalErnstAngularCoordinateLift,
   ContinuousLinearMap.smulRight_apply,axisRead,eAxis] <;> ring

/-- The two ordinary derivatives are the two actual eigenvalues of the
boost, not estimates of unidentified components of the time field. -/
private theorem tod6_differentiating_the_written_marked_time_motion_gives_its_two_genuine_boost_slots
 (κ:ℝ)(P:ℝ×Ω→Ω)(q:E)(ps:ContDiffAt ℝ ∞ P (0,(q 2,q 3))):
 let Y:=fderiv ℝ P (0,(q 2,q 3)) (1,0)
 genuineMaterialActionGenerator (originalErnstTwoNormalAction κ P) q=
 originalErnstAngularCoordinateLift (κ*(q 0)) (-(κ*(q 1))) Y:=by
 intro Y
 let β:E→L[ℝ]Ω:=(axisRead 2).prod (axisRead 3)
 let B:=originalErnstTwoNormalAction κ P
 have h(k:Ix4):ContDiff ℝ ∞ (fun w:ℝ×E=>w.2 k):=(axisRead k).contDiff.comp contDiff_snd
 have ang:=ps.comp (0,q) (contDiff_fst.prodMk ((h 2).prodMk (h 3))).contDiffAt
 have rv:ContDiff ℝ ∞ (fun w:ℝ×E=>κ*w.1):=contDiff_const.mul contDiff_fst
 have sm:ContDiffAt ℝ ∞ B (0,q):=((((((Real.contDiff_exp.comp rv).mul (h 0)).contDiffAt.smul contDiffAt_const).add
  (((Real.contDiff_exp.comp rv.neg).mul (h 1)).contDiffAt.smul contDiffAt_const)).add
  ((contDiffAt_fst.comp _ ang).smul contDiffAt_const)).add ((contDiffAt_snd.comp _ ang).smul contDiffAt_const))
 have ph:HasDerivAt (fun t:ℝ=>P (t,(q 2,q 3))) Y 0:=
  (ps.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
   ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) ((q 2,q 3):Ω)))
 have da:HasDerivAt (fun t:ℝ=>Real.exp (κ*t)*(q 0)) (κ*(q 0)) 0:=by
  simpa using (((hasDerivAt_id (0:ℝ)).const_mul κ).exp.mul_const (q 0))
 have db:HasDerivAt (fun t:ℝ=>Real.exp (-(κ*t))*(q 1)) (-(κ*(q 1))) 0:=by
  simpa [neg_mul] using (((hasDerivAt_id (0:ℝ)).const_mul κ).neg.exp.mul_const (q 1))
 have ph1:HasDerivAt (fun t:ℝ=>(P (t,(q 2,q 3))).1) Y.1 0:=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 ph
 have ph2:HasDerivAt (fun t:ℝ=>(P (t,(q 2,q 3))).2) Y.2 0:=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 ph
 have d:HasDerivAt (fun t:ℝ=>B (t,q))
  (originalErnstAngularCoordinateLift (κ*(q 0)) (-(κ*(q 1))) Y) 0:=by
  exact (((da.smul_const (eAxis 0)).add (db.smul_const (eAxis 1))).add (ph1.smul_const (eAxis 2))).add (ph2.smul_const (eAxis 3))
 let path:ℝ→ℝ×E:=fun t=>(t,q)
 have path':HasDerivAt path ((1,0):ℝ×E) 0:=(hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) q)
 have source:HasFDerivAt B (fderiv ℝ B (0,q)) (0,q):=(sm.differentiableAt (by simp)).hasFDerivAt
 have j:HasDerivAt (B ∘ path) (fderiv ℝ B (0,q) (1,0)) 0:=source.comp_hasDerivAt 0 path'
 exact j.unique d

theorem c30rTod6_the_real_positive_wedge_original_stationary_field_is_exactly_the_regular_boost_and_the_same_angular_velocity_under_its_true_unequal_null_unit_change
 (κ μ ν:ℝ)(P:ℝ×Ω→Ω)(z:E)(ps:ContDiffAt ℝ ∞ P (0,(z 2,z 3))):
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let v:=fderiv ℝ P (0,(z 2,z 3)) (1,0)
 genuineMaterialActionGenerator (originalErnstTwoNormalAction κ P) (F z)=F (c30rTod6TrueRegularBoostField κ v z):=by
 intro F v
 have a:((F z 2,F z 3):Ω)=(z 2,z 3):=by
  ext <;> simp [F,c30rTod6PhysicalNullRelabel,ContinuousLinearMap.smulRight_apply,eAxis,axisRead]
 change genuineMaterialActionGenerator (originalErnstTwoNormalAction κ P) (F z)=c30rTod6PhysicalNullRelabel μ ν (c30rTod6TrueRegularBoostField κ v z)
 rw [tod6_exact_relabel_of_the_regular_boost]
 have pp:ContDiffAt ℝ ∞ P (0,(F z 2,F z 3)):=by rw [a];exact ps
 have b:=tod6_differentiating_the_written_marked_time_motion_gives_its_two_genuine_boost_slots κ P (F z) pp
 simpa only [a] using b

theorem c30rTod6_the_same_actual_mixed_end_Killing_field_drives_the_normal_and_angular_legs_of_its_physical_comparison_lapse_in_all_positive_units
 (H:ClassificationInput (M:=M) (S:=S))(Y:Ω×C→M)(κ η:ℝ)(ep:0<η)
 (F₀:ℝ×C→C)(fc:Continuous F₀)(id₀:∀y,F₀ (0,y)=y)
 (act:∀p∈truePositiveNormalSquare η,∀s:ℝ,
   (Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀y,
   Y ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),F₀ (s,y))=H.flow.eval s (Y (p,y)))
 (i:C)(A:OriginalCountedPhysicalRindlerPatch H Y κ i):
 let θ:=A.θ;let P:=fun t:ℝ×Ω=>θ (F₀ (t.1,θ.symm t.2))
 ∃O:Set E,IsOpen O ∧ c30rTod5LiftArmScreen (θ i)∈O ∧ O⊆A.O ∧
 ∀(μ ν:ℝ)(z:E),let F:=c30rTod6PhysicalNullRelabel μ ν;let v:=fderiv ℝ P (0,(z 2,z 3)) (1,0)
 F z∈O→0<F z 0→0<F z 1→mfderiv STModel STModel A.X (F z) (F (c30rTod6TrueRegularBoostField κ v z))=H.T (A.X (F z)):=by
 intro θ P
 obtain ⟨O,op,mem,inc,ps,_,orig⟩:=
  the_very_same_actual_positive_double_normal_patch_produces_its_signed_original_Killing_vector_with_its_two_genuine_normal_boosts_and_native_angular_time_derivative H Y κ η ep F₀ fc id₀ act i A
 refine ⟨O,op,mem,inc,?_⟩
 intro μ ν z F v zin qa qb
 have a:((F z 2,F z 3):Ω)=(z 2,z 3):=by
  ext <;> simp [F,c30rTod6PhysicalNullRelabel,ContinuousLinearMap.smulRight_apply,eAxis,axisRead]
 have paid:ContDiffAt ℝ ∞ P (0,(z 2,z 3)):=by simpa only [a] using ps (F z) zin
 rw [←c30rTod6_the_real_positive_wedge_original_stationary_field_is_exactly_the_regular_boost_and_the_same_angular_velocity_under_its_true_unequal_null_unit_change κ μ ν P z paid]
 exact orig _ zin qa qb

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_real_positive_wedge_original_stationary_field_is_exactly_the_regular_boost_and_the_same_angular_velocity_under_its_true_unequal_null_unit_change
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_actual_mixed_end_Killing_field_drives_the_normal_and_angular_legs_of_its_physical_comparison_lapse_in_all_positive_units