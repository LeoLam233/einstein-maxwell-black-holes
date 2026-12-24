import TOD4_S1_ACTUAL_TEMPORAL_AUXILIARY_EXP_TRUE_JOINT_R2
import GEODESIC_ACTUAL_SPRAY_UNIQUENESS_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- The one auxiliary Exp used for averaging fixes each point of
its entire native zero section, not only the chosen chart centre. -/
theorem actualS1_auxiliary_exp_fixes_whole_native_zero_section
    {G : Cov2} {O : Set SpaceTimeModel} {q : SpaceTimeModel}
    (A : ActualChartIVP G O q) (S : RegularSpray G O) (x : SpaceTimeModel)
    (X : (x,0)∈A.domain) :
    A.exp (x,0)=x := by
  have Z : (0:ℝ)∈Icc (-1) 1 := ⟨by norm_num,by norm_num⟩
  have P := (A.unitArc_true X 0 Z).1
  rw [A.unitArc_zero] at P
  let h : ℝ→GeodesicState := fun _=>(x,0)
  have hd : TrueGeodesicArc G O h (Icc (0:ℝ) 1) := by
    intro t _
    refine ⟨P,?_⟩
    rw [show geodesicField G (h t)=0 from geodesicField_zero G x]
    exact hasDerivAt_const t (x,0)
  have D : TrueGeodesicArc G O (A.unitArc (x,0)) (Icc (0:ℝ) 1) :=
    fun t T=>A.unitArc_true X t ⟨(by norm_num : (-1:ℝ)≤0).trans T.1,T.2⟩
  have M := trueGeodesicArc_unique S D hd (A.unitArc_zero (x,0))
  rw [←A.unitArc_one X]
  exact congrArg Prod.fst (M (show (1:ℝ)∈Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩))

theorem actualS1_auxiliary_exp_horizontal_derivative_is_identity_on_zero_section
    {G : Cov2} {O : Set SpaceTimeModel} {q : SpaceTimeModel}
    (A : ActualChartIVP G O q) (S : RegularSpray G O) (x : SpaceTimeModel)
    (X : (x,0)∈A.domain) (w : SpaceTimeModel) :
    fderiv ℝ A.exp (x,0) (w,0)=w := by
  let j : SpaceTimeModel→L[ℝ]GeodesicState :=
    (ContinuousLinearMap.id ℝ SpaceTimeModel).prod 0
  have J (v : SpaceTimeModel) : j v=(v,0) := rfl
  have near : A.exp∘j=ᶠ[𝓝 x] id := by
    filter_upwards [j.continuous.continuousAt.tendsto.eventually
      (A.domain_open.eventually_mem (show j x∈A.domain from X))] with y Y
    exact actualS1_auxiliary_exp_fixes_whole_native_zero_section A S y Y
  have Areg : ContDiffAt ℝ (1+1) A.exp (x,0) := (A.joint_regular X).snd
  have D := (Areg.differentiableAt (by decide)).hasFDerivAt.comp x j.hasFDerivAt
  have F := D.congr_of_eventuallyEq near.symm
  have E : (fderiv ℝ A.exp (x,0)).comp j=ContinuousLinearMap.id ℝ SpaceTimeModel :=
    F.unique (hasFDerivAt_id x)
  exact congrArg (fun D : SpaceTimeModel→L[ℝ]SpaceTimeModel=>D w) E

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_auxiliary_exp_fixes_whole_native_zero_section
#print axioms EMClassification.Tod4.actualS1_auxiliary_exp_horizontal_derivative_is_identity_on_zero_section