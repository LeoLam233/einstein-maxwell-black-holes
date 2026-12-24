import TOD4_S1_ACTUAL_TEMPORAL_EXP_AVERAGE_SAME_ROUGH_PATH_VALUE_R5
import TOD4_S1_ACTUAL_TEMPORAL_EXP_PARTIAL_JACOBIAN_NONSINGULAR_R4
import TOD4_S1_ACTUAL_TEMPORAL_EXP_KERNEL_COMMON_COMPACT_WINDOW_R4
import TOD4_S1_ACTUAL_EXISTING_ROOM_INVERSE_WHOLE_OPEN_SMOOTH_R2

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- The chosen true auxiliary exponential smooths every bounded
nonnegative Borel function by the same original tangent average,
on one real local chart. No Jacobian regularity, inverse existence
or support chart is assumed separately by the caller. -/
theorem actualS1_true_auxiliary_exp_produces_original_local_Borel_smoother
    (g : Cov2) (O : Set SpaceTimeModel) (Oo : IsOpen O) (q : SpaceTimeModel) (qO : q∈O)
    (GS : ∀ i j,ContDiffOn ℝ ∞ (fun x=>g x i j) O)
    (det : ∀ x∈O,(g x).det≠0) :
    ∃ (A : ActualChartIVP g O q) (U : Set SpaceTimeModel) (ε : ℝ),
      IsOpen U ∧ q∈U ∧ 0<ε ∧
      ∀ (ρ : GeodesicState→ℝ),ContDiff ℝ ∞ ρ→
         (∀ x∈U,∀ v : SpaceTimeModel,ε<‖v‖→ρ (x,v)=0)→
      ∀ (f : SpaceTimeModel→ℝ),Measurable f→∀ M : ℝ,
        (∀ y,0≤f y)→(∀ y,f y≤M)→
        ContDiffOn ℝ ∞ (fun x=>∫ v,ρ (x,v)*f (A.exp (x,v))) U := by
  obtain ⟨A,AS⟩ := actualS1_auxiliary_written_Exp_produces_original_smooth_IVP g O Oo q qO GS det
  obtain ⟨e,E,e0,qE,_⟩ := actualS1_auxiliary_written_Exp_joint_inverse_is_smooth_at_diagonal A AS
  have ec : (e : GeodesicState→GeodesicState)=A.joint := funext E
  have ES : ContDiffOn ℝ ∞ e A.domain := by
    rw [ec]
    intro w W
    exact (contDiffAt_fst.prodMk (A.actual_exp_contDiffAt_infty AS W)).contDiffWithinAt
  have q0 : e (q,0)=(q,q) := by rw [show e (q,0)=A.joint (q,0) from E _,A.joint_rest]
  obtain ⟨W,Wo,eW,WE,WS⟩ := actualS1_existing_room_inverse_is_smooth_on_one_open_target
    e (q,0) e0 A.domain A.domain_open A.domain_mem ES ActualChartIVP.shear
    (by simpa only [ec] using A.joint_deriv_rest)
  let W' := W∩(e.target∩e.symm ⁻¹' A.domain)
  have W'o : IsOpen W' := Wo.inter
    (e.continuousOn_symm.isOpen_inter_preimage e.open_target A.domain_open)
  have qW' : (q,q)∈W' := by
    refine ⟨q0 ▸ eW,qE,?_⟩
    change e.symm (q,q)∈A.domain
    rw [←q0,e.left_inv e0]
    exact A.domain_mem
  obtain ⟨U,V,K,ε,Uo,qU,Vo,Kc,KV,H,ε0,LC⟩ :=
    actualS1_original_exp_kernel_has_common_compact_window e A.exp E q e0 q0 W' W'o qW'
  have B : ContDiffOn ℝ ∞ (Function.uncurry (actualS1ExpKernelBack e)) (U×ˢV) :=
    (WS.mono (fun _ Z=>(H Z).1)).snd
  have D (z : GeodesicState) (Z : z∈U×ˢV) :
      (actualS1ExpKernelJacobian (actualS1ExpKernelBack e) z).det≠0 := by
    have F := H Z
    have S := WS.contDiffAt (Wo.mem_nhds F.1)
    have S' := ES.contDiffAt (A.domain_open.mem_nhds F.2.2)
    exact actualS1_original_exp_inverse_partial_jacobian_nonsingular e A.exp E z F.2.1
      (S.differentiableAt (by simp)) (S'.differentiableAt (by simp))
  refine ⟨A,U,ε,Uo,qU,ε0,?_⟩
  intro ρ ρS P f fm M f0 fM
  refine actualS1_original_exponential_average_of_same_rough_path_is_smooth
    e A.exp E U V K Uo Vo Kc KV (fun _ Z=>(H Z).2.1) B D ρ ρS ?_ f fm M f0 fM
  intro x X v Q
  exact P x X v (lt_of_not_ge (fun V'=>Q (LC x X v V')))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_auxiliary_exp_produces_original_local_Borel_smoother
