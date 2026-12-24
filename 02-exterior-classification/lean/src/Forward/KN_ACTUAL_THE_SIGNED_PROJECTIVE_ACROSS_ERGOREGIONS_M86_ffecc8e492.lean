import TOD2_FORWARD_KN_ACTUAL_ONE_INTRINSIC_RANK_PULL_OF_THE_ORIGINAL_METRIC_AND_THE_SAME_SECTION_CLOCK_READS_THE_WHOLE_TRANSFORMED_METRIC_IN_FOUR_REAL_DIRECTIONAL_COLUMNS_M82
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 StationaryRotation StationaryTransform ChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_projective_rank_pull_has_an_explicit_sherman_morrison_inverse_on_the_genuine_physical_tangent_and_preserves_the_original_Lorentz_signature_without_a_timelike_Killing_assumption
    (B:ChartBilinear) (T:E) (dt:E→L[ℝ]ℝ) (δ:ℝ) (dp:0<δ) (gap:1+B T T≠0) (clock:dt T=1)
    (L:E≃L[ℝ]E) (lor:∀u v,B u v= -(L u 0*L v 0)+∑i:Fin 3,L u i.succ*L v i.succ):
    let w:=knActualOriginalSectionPrimitiveCLM B T dt δ
    let j:=knActualOriginalSectionRankCLM T w δ
    ∃ A:E≃L[ℝ]E,(∀u,A u=j u) ∧ (∀u,A.symm u=u-w u • T) ∧
      ∃Λ:E≃L[ℝ]E,(∀u,Λ u=Real.sqrt δ • L (A u)) ∧
      ∀u v,knActualOriginalSectionTransformedMetricCLM B T dt δ u v=
        -(Λ u 0*Λ v 0)+∑i:Fin 3,Λ u i.succ*Λ v i.succ:=by
  intro w j
  have wt:w T=1-δ:=by
    change -(δ/(1+B T T))*B T T+(1-δ/(1+B T T))*dt T=_
    rw [clock];field_simp [gap];ring
  let k:E→L[ℝ]E:=ContinuousLinearMap.id ℝ E-w.smulRight T
  have jk(u:E):j (k u)=u:=by
    change u-w u • T+(δ⁻¹*w (u-w u • T)) • T=u
    rw [map_sub,map_smul,wt]
    change u-w u • T+(δ⁻¹*(w u-w u*(1-δ))) • T=u
    rw [show δ⁻¹*(w u-w u*(1-δ))=w u by field_simp [dp.ne'];ring]
    exact sub_add_cancel u _
  have kj(u:E):k (j u)=u:=by
    change (u+(δ⁻¹*w u) • T)-w (u+(δ⁻¹*w u) • T) • T=u
    rw [map_add,map_smul,wt]
    change (u+(δ⁻¹*w u) • T)-(w u+(δ⁻¹*w u)*(1-δ)) • T=u
    rw [show w u+(δ⁻¹*w u)*(1-δ)=δ⁻¹*w u by field_simp [dp.ne'];ring]
    exact add_sub_cancel_right _ _
  let A:E≃L[ℝ]E:=(LinearEquiv.ofBijective j.toLinearMap ⟨(show Function.LeftInverse k j from kj).injective,(show Function.RightInverse k j from jk).surjective⟩).toContinuousLinearEquiv
  let t:=Real.sqrt δ
  have tp:0<t:=Real.sqrt_pos.mpr dp
  let b:E→ₗ[ℝ]E:=t • (LinearMap.id:E→ₗ[ℝ]E)
  have bi:Function.Injective b:=by
    intro u v eq
    change t • u=t • v at eq
    have g:=congrArg (fun z:E=>t⁻¹ • z) eq
    simpa only [smul_smul,inv_mul_cancel₀ tp.ne',one_smul] using g
  have bs:Function.Surjective b:=by
    intro u
    refine ⟨t⁻¹ • u,?_⟩
    change t • (t⁻¹ • u)=u
    rw [smul_smul,mul_inv_cancel₀ tp.ne',one_smul]
  let S:E≃L[ℝ]E:=(LinearEquiv.ofBijective b ⟨bi,bs⟩).toContinuousLinearEquiv
  let Λ: E≃L[ℝ]E:=(A.trans L).trans S
  refine ⟨A,fun _=>rfl,?_,Λ,fun _=>rfl,?_⟩
  · intro x
    apply A.injective
    rw [A.apply_symm_apply]
    exact (jk x).symm
  · intro u v
    change δ*B (j u) (j v)= -((t*(L (j u) 0))*(t*(L (j v) 0)))+
      ∑i:Fin 3,(t*(L (j u) i.succ))*(t*(L (j v) i.succ))
    rw [lor,←Real.sq_sqrt dp.le]
    change t^2*_ = _
    simp only [Fin.sum_univ_three]
    ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_projective_rank_pull_has_an_explicit_sherman_morrison_inverse_on_the_genuine_physical_tangent_and_preserves_the_original_Lorentz_signature_without_a_timelike_Killing_assumption
