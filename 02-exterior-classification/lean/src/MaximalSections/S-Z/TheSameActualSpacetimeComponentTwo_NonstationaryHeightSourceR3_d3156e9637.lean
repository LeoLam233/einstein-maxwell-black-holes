import C30RTod5TheUniversalPhysicalSlopeCurrentIsSmoothInTheTrueMatrixAndConormalAndHasUniformDerivativesOnEachCompactRegularPriceBookR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "M4" => Matrix Ix4 Ix4 ℝ

private def tod5ActualPhysicalMatrixEntry (i j:Ix4):M4→L[ℝ]ℝ:=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Ix4=>ℝ) j).comp
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Ix4=>Ix4→ℝ) i)

private theorem tod5_actual_four_matrix_fderiv_reads_all_its_own_scalar_operators
    (G:Cov2)(z:E)(D:DifferentiableAt ℝ G z)(i j:Ix4)(v:E):
    fderiv ℝ (fun x=>G x i j) z v=fderiv ℝ G z v i j:=by
  let P:=tod5ActualPhysicalMatrixEntry i j
  have h:HasFDerivAt (fun x=>G x i j) (P.comp (fderiv ℝ G z)) z:=
    P.hasFDerivAt.comp z D.hasFDerivAt
  rw [h.fderiv]
  rfl

private theorem tod5_own_four_matrix_norm_is_bounded_by_its_literal_sixteen_entries
    (A:M4)(B:ℝ)(B0:0≤B)(h:∀i j:Ix4,‖A i j‖≤B):‖A‖≤B:=by
  change ‖(A : Ix4→Ix4→ℝ)‖≤B
  refine (pi_norm_le_iff_of_nonneg (x:=(A:Ix4→Ix4→ℝ)) B0).mpr (fun i=>?_ )
  exact (pi_norm_le_iff_of_nonneg (x:=(A i:Ix4→ℝ)) B0).mpr (h i)

private theorem tod5_actual_matrix_operator_price_from_exact_scalar_derivative_rows
    (G:Cov2)(z:E)(D:DifferentiableAt ℝ G z)(B:ℝ)(B0:0≤B)
    (g:∀i j:Ix4,‖fderiv ℝ (fun x=>G x i j) z‖≤B):
    ‖fderiv ℝ G z‖≤B:=by
  refine (fderiv ℝ G z).opNorm_le_bound B0 (fun v=>?_ )
  refine tod5_own_four_matrix_norm_is_bounded_by_its_literal_sixteen_entries (fderiv ℝ G z v) (B*‖v‖)
    (mul_nonneg B0 (norm_nonneg _)) (fun i j=>?_ )
  rw [←tod5_actual_four_matrix_fderiv_reads_all_its_own_scalar_operators G z D i j v]
  exact ((fderiv ℝ (fun x=>G x i j) z).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (g i j) (norm_nonneg _))

/-- The uniform two-jet control is expressed on the *true spacetime*
coordinate slots. Regrouping the same sixteen entries into the genuine
matrix therefore controls both the original metric derivative and the
derivative of its own time derivative, irrespective of the family index. -/
theorem c30rTod5_a_true_componentwise_two_jet_price_controls_its_physical_whole_metric_and_the_differentiated_time_row_operator
    (G:Cov2)(W K:Set E)(Wo:IsOpen W)(KW:K⊆W)(B:ℝ)(B0:0≤B)
    (S:∀i j:Ix4,ContDiffOn ℝ ∞ (fun x=>G x i j) W)
    (g:∀i j,∀n:ℕ,n≤2→∀z∈K,‖iteratedFDeriv ℝ n (fun x=>G x i j) z‖≤B):
    ContDiffOn ℝ ∞ G W ∧
    ∀z∈K,‖G z‖≤B ∧ ‖fderiv ℝ G z‖≤B ∧
      ‖fderiv ℝ G z (eAxis 0)‖≤B*‖eAxis 0‖ ∧
      ‖fderiv ℝ (fun x=>fderiv ℝ G x (eAxis 0)) z‖≤B*‖eAxis 0‖:=by
  have gs:ContDiffOn ℝ ∞ G W:=by
    change ContDiffOn ℝ ∞ (fun x:E=>(fun i j:Ix4=>G x i j)) W
    exact contDiffOn_pi.mpr (fun i=>contDiffOn_pi.mpr (S i))
  let Gt:Cov2:=fun x=>fderiv ℝ G x (eAxis 0)
  have GtS:ContDiffOn ℝ ∞ Gt W:=
    ((gs.fderiv_of_isOpen Wo (m:=∞) (by simp)).clm_apply contDiffOn_const)
  refine ⟨gs,?_⟩
  intro z zk
  have zw:=KW zk
  have GD:DifferentiableAt ℝ G z:=(gs.contDiffAt (Wo.mem_nhds zw)).differentiableAt (by simp)
  have TD:DifferentiableAt ℝ Gt z:=(GtS.contDiffAt (Wo.mem_nhds zw)).differentiableAt (by simp)
  have f₀:‖G z‖≤B:=tod5_own_four_matrix_norm_is_bounded_by_its_literal_sixteen_entries (G z) B B0 (fun i j=>by
    simpa only [norm_iteratedFDeriv_zero] using g i j 0 (by norm_num) z zk)
  have f₁:‖fderiv ℝ G z‖≤B:=
    tod5_actual_matrix_operator_price_from_exact_scalar_derivative_rows G z GD B B0 (fun i j=>by
      simpa only [norm_iteratedFDeriv_one] using g i j 1 (by norm_num) z zk)
  have same(i j:Ix4):(fun x=>Gt x i j)=ᶠ[𝓝 z]
      (fun x=>fderiv ℝ (fun y=>G y i j) x (eAxis 0)):=
    (Wo.eventually_mem zw).mono (fun x xW=>
      (tod5_actual_four_matrix_fderiv_reads_all_its_own_scalar_operators G x
        ((gs.contDiffAt (Wo.mem_nhds xW)).differentiableAt (by simp)) i j (eAxis 0)).symm)
  refine ⟨f₀,f₁,((fderiv ℝ G z).le_opNorm _).trans (mul_le_mul_of_nonneg_right f₁ (norm_nonneg _)),?_⟩
  apply tod5_actual_matrix_operator_price_from_exact_scalar_derivative_rows Gt z TD _ (mul_nonneg B0 (norm_nonneg _))
  intro i j
  let f:E→ℝ:=fun x=>G x i j
  let ev:=ContinuousLinearMap.apply ℝ ℝ (eAxis 0)
  have fS:ContDiffAt ℝ ∞ f z:=(S i j).contDiffAt (Wo.mem_nhds zw)
  have fD:ContDiffAt ℝ 1 (fderiv ℝ f) z:=fS.fderiv_right (m:=1) (by simp)
  have o:HasFDerivAt (fun x=>fderiv ℝ f x (eAxis 0)) (ev.comp (fderiv ℝ (fderiv ℝ f) z)) z:=
    ev.hasFDerivAt.comp z (fD.differentiableAt one_ne_zero).hasFDerivAt
  have fprice:‖fderiv ℝ (fderiv ℝ f) z‖≤B:=by
    have e:‖iteratedFDeriv ℝ (1+1) f z‖≤B:=g i j 2 le_rfl z zk
    rw [←norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one] at e
    exact e
  rw [(same i j).fderiv_eq,o.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have evPrice:‖ev‖≤‖eAxis 0‖:=ev.opNorm_le_bound (norm_nonneg _) (fun d=>by
    change ‖d (eAxis 0)‖≤‖eAxis 0‖*‖d‖
    exact (d.le_opNorm _).trans_eq (mul_comm _ _))
  exact (mul_le_mul evPrice fprice (norm_nonneg (fderiv ℝ (fderiv ℝ f) z))
    (norm_nonneg (eAxis 0))).trans_eq (mul_comm _ _)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_true_componentwise_two_jet_price_controls_its_physical_whole_metric_and_the_differentiated_time_row_operator
