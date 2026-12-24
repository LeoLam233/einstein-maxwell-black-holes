import TOD4_DEGENERATE_END_ACTUAL_NH_SAME_ELECTROVAC_SCREEN_EQUATIONS_R4
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Derivatives of the genuine rescaled fields pass through
one fixed smooth read of their jets. The receiving field is
the actual chart limit, not an independently assigned source. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem actualNH_moving_CLM_comp_tends_to_actual_comp
    (An : ℕ→Y→L[ℝ] Z) (Bn : ℕ→X→L[ℝ]Y) (A : Y→L[ℝ]Z) (B : X→L[ℝ]Y)
    (a : Tendsto An atTop (𝓝 A)) (b : Tendsto Bn atTop (𝓝 B)) :
    Tendsto (fun n=>(An n).comp (Bn n)) atTop (𝓝 (A.comp B)) := by
  have h : Tendsto (fun n=>‖An n-A‖*‖Bn n‖+‖A‖*‖Bn n-B‖) atTop (𝓝 0) := by
    have ka : Tendsto (fun _ : ℕ=>A) atTop (𝓝 A) := tendsto_const_nhds
    have kb : Tendsto (fun _ : ℕ=>B) atTop (𝓝 B) := tendsto_const_nhds
    have a' := (a.sub ka).norm
    have b' := (b.sub kb).norm
    simpa only [sub_self,norm_zero,zero_mul,mul_zero,zero_add] using
      ((a'.mul b.norm).add (b'.const_mul ‖A‖))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ h
  apply Eventually.of_forall
  intro n
  have E : (An n).comp (Bn n)-A.comp B=(An n-A).comp (Bn n)+A.comp (Bn n-B) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply,_root_.sub_apply,_root_.add_apply,map_sub]
    abel
  rw [E]
  exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
    (ContinuousLinearMap.opNorm_comp_le _ _))

theorem actualNH_same_smooth_written_read_keeps_true_limiting_first_jet
    (F : Y→Z) (U : Set Y) (Uo : IsOpen U) (FC : ContDiffOn ℝ 1 F U)
    (u : ℕ→X→Y) (v : X→Y) (x : X) (V : v x∈U)
    (uc : ∀ n,DifferentiableAt ℝ (u n) x) (vc : DifferentiableAt ℝ v x)
    (L : Tendsto (fun n=>u n x) atTop (𝓝 (v x)))
    (DL : Tendsto (fun n=>fderiv ℝ (u n) x) atTop (𝓝 (fderiv ℝ v x))) :
    Tendsto (fun n=>F (u n x)) atTop (𝓝 (F (v x))) ∧
      Tendsto (fun n=>fderiv ℝ (F∘u n) x) atTop (𝓝 (fderiv ℝ (F∘v) x)) := by
  have DF : ContinuousOn (fderiv ℝ F) U :=
    (FC.fderiv_of_isOpen Uo (m:=0) (by norm_num)).continuousOn
  have c := (DF.continuousAt (Uo.mem_nhds V)).tendsto.comp L
  have A := actualNH_moving_CLM_comp_tends_to_actual_comp (fun n=>fderiv ℝ F (u n x))
    (fun n=>fderiv ℝ (u n) x) (fderiv ℝ F (v x)) (fderiv ℝ v x) c DL
  have d0 := ((FC.contDiffAt (Uo.mem_nhds V)).differentiableAt one_ne_zero).hasFDerivAt
  have E : fderiv ℝ (F∘v) x=(fderiv ℝ F (v x)).comp (fderiv ℝ v x) :=
    (d0.comp x vc.hasFDerivAt).fderiv
  rw [E]
  refine ⟨(FC.continuousOn.continuousAt (Uo.mem_nhds V)).tendsto.comp L,A.congr' ?_⟩
  filter_upwards [L.eventually (Uo.eventually_mem V)] with n M
  exact (((FC.contDiffAt (Uo.mem_nhds M)).differentiableAt one_ne_zero).hasFDerivAt.comp
    x (uc n).hasFDerivAt).fderiv.symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_moving_CLM_comp_tends_to_actual_comp
#print axioms EMClassification.Tod4.actualNH_same_smooth_written_read_keeps_true_limiting_first_jet