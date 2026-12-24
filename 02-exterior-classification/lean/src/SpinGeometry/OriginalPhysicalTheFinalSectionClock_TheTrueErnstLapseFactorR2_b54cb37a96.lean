import C30RSeatSpin.OriginalPhysicalTheSameActualFixedAlphaGraphPaysItsIntrinsicScalarFromItsClockFreeWrittenMetricAndThirdHeightJetsR2
import TOD2_FORWARD_KN_ACTUAL_ONE_INTRINSIC_RANK_PULL_OF_THE_ORIGINAL_METRIC_AND_THE_SAME_SECTION_CLOCK_READS_THE_WHOLE_TRANSFORMED_METRIC_IN_FOUR_REAL_DIRECTIONAL_COLUMNS_M82

/-! The pressure estimates use the clock-free rank form. The original
transformed spacetime metric, in contrast, has the true final section
clock in its rank map. The single change P fixes all actual spatial
directions, moves only along the same stationary vector and reads the
already chosen physical unit normal. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Matrix Tod4 Recovery StationaryRicci StationaryTransform ChartCovariance
open scoped Topology Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem the_same_final_section_unit_normal_and_Killing_lapse_are_read_in_its_clock_free_rank_metric_by_the_exact_original_stationary_clock_factor
    (B : ChartBilinear) (T : E) (dt : E→L[ℝ]ℝ) (d : ℝ)
    (d0 : d≠0) (q0 : 1+B T T≠0) (clock : dt T=1)
    (sym : ∀v w : E,B v w=B w v) :
    let q:=1+B T T
    let P:=ContinuousLinearMap.id ℝ E+(((q/d-1) • dt).smulRight T)
    let G:=knActualOriginalSectionTransformedMetricCLM B T dt d
    let G₀:=nativeOriginalEndCylinderRankForm B T d
    (∀u v,G u v=G₀ (P u) (P v)) ∧
    (∀u,dt u=0→P u=u) ∧
    P T=(q/d) • T ∧
    ∀ν : E,G ν ν= -1 → (∀u,dt u=0→G ν u=0) →
      G₀ (P ν) (P ν)= -1 ∧ (∀u,dt u=0→G₀ (P ν) u=0) ∧
      -(G ν T)=(q/d)* (-(G₀ (P ν) T)) := by
  intro q P G G₀
  let R := knActualOriginalSectionRankCLM T (knActualOriginalSectionPrimitiveCLM B T dt d) d
  let S := knActualOriginalSectionRankCLM T ((-(d/q)) • B T) d
  have qn : q≠0 := q0
  have pa (u : E) : P u=u+((q/d-1)*dt u) • T := by
    change u+(((q/d-1) • dt) u) • T=_
    rw [_root_.smul_apply,smul_eq_mul]
  have Sa (u : E) : S u=u+(-q⁻¹*B T u) • T := by
    change u+(d⁻¹*(-(d/q)*B T u)) • T=_
    have e : d⁻¹*(-(d/q)*B T u)= -q⁻¹*B T u := by field_simp [d0,qn] <;> ring
    rw [e]
  have Rv (u : E) : R u=u+(-q⁻¹*B T u+(d⁻¹-q⁻¹)*dt u) • T := by
    change u+(d⁻¹*(-(d/q)*B T u+(1-d/q)*dt u)) • T=_
    have e : d⁻¹*(-(d/q)*B T u+(1-d/q)*dt u)= -q⁻¹*B T u+(d⁻¹-q⁻¹)*dt u := by
      field_simp [d0,qn] <;> ring
    rw [e]
  have ST : S T=q⁻¹ • T := by
    have e : (1:ℝ)+(-q⁻¹*B T T)=q⁻¹ := by
      have qd : q=1+B T T := rfl
      field_simp [qn]
      linarith only [qd]
    calc
      S T=T+(-q⁻¹*B T T) • T := Sa _
      _=(1+(-q⁻¹*B T T)) • T := by rw [add_smul,one_smul]
      _=_ := by rw [e]
  have split (u : E) : R u=S (P u) := by
    rw [Rv,pa,map_add,map_smul,ST,Sa,smul_smul,add_assoc,←add_smul]
    have e : (q/d-1)*dt u*q⁻¹=(d⁻¹-q⁻¹)*dt u := by field_simp [d0,qn] <;> ring
    rw [e]
  have eval (u v : E) : G₀ u v=d*B (S u) (S v) := by
    change nativeOriginalEndCylinderRankForm B T d u v=_
    rw [the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression,Sa u,Sa v]
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    rw [sym u T]
    have qd : B T T=q-1 := by dsimp only [q]; ring
    have den : 1+B T T=q := rfl
    rw [den,qd]
    field_simp [qn] <;> ring
  have pairs (u v : E) : G u v=G₀ (P u) (P v) := by
    change d*B (R u) (R v)=_
    rw [split u,split v,eval]
  have tangent (u : E) (hu : dt u=0) : P u=u := by rw [pa,hu,mul_zero,zero_smul,add_zero]
  have pT : P T=(q/d) • T := by
    rw [pa,clock,mul_one]
    calc
      _=(1+(q/d-1)) • T := by rw [add_smul,one_smul]
      _=_ := by rw [show (1:ℝ)+(q/d-1)=q/d by ring]
  refine ⟨pairs,tangent,pT,?_⟩
  intro ν unit orth
  refine ⟨(pairs ν ν).symm.trans unit,?_,?_⟩
  · intro v hv
    have o := orth v hv
    rw [pairs ν v,tangent v hv] at o
    exact o
  · rw [pairs,pT,map_smul,smul_eq_mul]
    ring

#print axioms the_same_final_section_unit_normal_and_Killing_lapse_are_read_in_its_clock_free_rank_metric_by_the_exact_original_stationary_clock_factor
end
end EMClassification.Tod3.C30RSeatFlux
