import TOD2_NORM_ANALYSIS_ACTUAL_EUCLIDEAN_FINITE_AXIS_DERIVATIVE_R4

/-! Twice take the derivative limit on the same Euclidean normed
space. The conclusions identify the actual derivatives of the limit
pointwise, not just an abstract distributional Hessian. -/
namespace EMClassification
open Set Filter Metric Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem norm_actual_axis_covector_reads_component (a:Ix3→ℝ) (i:Ix3) :
    normActualAxisCovector a (endUnitAxis i)=a i := by
  rw [norm_actual_axis_covector_evaluation]
  have A (j:Ix3) : endUnitAxis i j=(if i=j then 1 else 0) := rfl
  simp [A,mul_ite]

theorem norm_actual_same_functions_C2_from_compact_axis_limits
    (u:ℕ→SpaceModel→ℝ) (v:SpaceModel→ℝ) (d:Ix3→SpaceModel→ℝ)
    (H:Ix3→Ix3→SpaceModel→ℝ) (U:∀ n,ContDiff ℝ 2 (u n))
    (V:∀x,Tendsto (fun n=>u n x) atTop (𝓝 (v x)))
    (A:∀ i S,IsCompact S→TendstoUniformlyOn (fun n=>graphDir (endUnitAxis i) (u n)) (d i) atTop S)
    (B:∀ i j S,IsCompact S→TendstoUniformlyOn
      (fun n=>graphDir (endUnitAxis i) (graphDir (endUnitAxis j) (u n))) (H i j) atTop S)
    (Q:∀i j,Continuous (H i j)) :
    ContDiff ℝ 2 v ∧
      (∀i:Ix3,graphDir (endUnitAxis i) v=d i) ∧
      ∀i j:Ix3,graphDir (endUnitAxis i) (graphDir (endUnitAxis j) v)=H i j := by
  have LM (F:ℕ→Ix3→SpaceModel→ℝ) (G:Ix3→SpaceModel→ℝ)
      (K:∀ i S,IsCompact S→TendstoUniformlyOn (fun n=>F n i) (G i) atTop S) :
      TendstoLocallyUniformlyOn (fun n x=>normActualAxisCovector (fun i=>F n i x))
        (fun x=>normActualAxisCovector (fun i=>G i x)) atTop univ := by
    apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
    intro x _
    refine ⟨closedBall x 1,?_ ,norm_actual_axis_covector_compact_uniform F G _
      (fun i=>K i _ (isCompact_closedBall x 1))⟩
    simpa only [nhdsWithin_univ] using closedBall_mem_nhds x (by norm_num : 0<(1:ℝ))
  have nD (n:ℕ) (i:Ix3) : ContDiff ℝ 1 (graphDir (endUnitAxis i) (u n)) :=
    ((U n).fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
  have DP (j:Ix3) (x:SpaceModel) : HasFDerivAt (d j) (normActualAxisCovector (fun i=>H i j x)) x := by
    refine hasFDerivAt_of_tendstoLocallyUniformlyOn
      (f:=fun n=>graphDir (endUnitAxis j) (u n)) (g:=d j) (x:=x) isOpen_univ
      (LM (fun n i=>graphDir (endUnitAxis i) (graphDir (endUnitAxis j) (u n))) (fun i=>H i j)
        (fun i S h=>B i j S h)) ?_ ?_ (Set.mem_univ x)
    · intro n z _
      have T := ((nD n j).differentiable one_ne_zero z).hasFDerivAt
      rw [←norm_actual_axis_covector_reads_same_CLM (fderiv ℝ (graphDir (endUnitAxis j) (u n)) z)] at T
      exact T
    · intro z _
      exact (A j ({z}:Set SpaceModel) isCompact_singleton).tendsto_at (by simp)
  have JP (x:SpaceModel) : HasFDerivAt v (normActualAxisCovector (fun i=>d i x)) x := by
    refine hasFDerivAt_of_tendstoLocallyUniformlyOn (f:=u) (g:=v) (x:=x) isOpen_univ
      (LM (fun n i=>graphDir (endUnitAxis i) (u n)) d A)
      ?_ (fun z _=>V z) (Set.mem_univ x)
    intro n z _
    have T := ((U n).differentiable (by decide) z).hasFDerivAt
    rw [←norm_actual_axis_covector_reads_same_CLM (fderiv ℝ (u n) z)] at T
    exact T
  have Dd (j:Ix3) : ContDiff ℝ 1 (d j) := by
    apply contDiff_one_iff_fderiv.mpr
    refine ⟨fun x=>(DP j x).differentiableAt,?_⟩
    rw [show fderiv ℝ (d j)=fun x=>normActualAxisCovector (fun i=>H i j x) from funext
      (fun x=>(DP j x).fderiv)]
    exact (norm_actual_axis_covector_contDiff 0 _ (fun i=>contDiff_zero.mpr (Q i j))).continuous
  have G (i:Ix3) : graphDir (endUnitAxis i) v=d i := by
    funext x
    unfold graphDir
    rw [(JP x).fderiv,norm_actual_axis_covector_reads_component]
  refine ⟨?_,G,?_⟩
  · rw [show (2:WithTop ENat)=1+1 by norm_num,contDiff_succ_iff_fderiv]
    refine ⟨fun x=>(JP x).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ v=fun x=>normActualAxisCovector (fun i=>d i x) from funext
      (fun x=>(JP x).fderiv)]
    exact norm_actual_axis_covector_contDiff 1 d Dd
  · intro i j
    rw [G]
    funext x
    unfold graphDir
    rw [(DP j x).fderiv,norm_actual_axis_covector_reads_component]

end
end EMClassification
#print axioms EMClassification.norm_actual_same_functions_C2_from_compact_axis_limits
