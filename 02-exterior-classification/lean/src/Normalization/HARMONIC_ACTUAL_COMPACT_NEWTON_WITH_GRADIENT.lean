import TOD2_NORM_ANALYSIS_ACTUAL_C2_FROM_SAME_AXIS_LIMITS_R5
import TOD2_NORM_ANALYSIS_ACTUAL_COMPACT_KERNEL_SOURCE_POINT_LIMIT_R3
import TOD2_NORM_ANALYSIS_ACTUAL_HOLDER_MODULUS_TO_COMPACT_LIMIT_R3
import TOD4_SCHAUDER_ACTUAL_NEWTON_HOLDER_OPERATOR

/-! The compensated Hessian of an actual compact Hölder source is
the classical Hessian of its own Newton convolution. Every limit
uses the existing smooth mollifications of that same source. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1000000 in
theorem norm_actual_same_compact_Holder_Newton_full_derivative_receipt
    (f:SpaceModel→ℝ) (S α A:ℝ) (a0:0<α) (a1:α<1) (A0:0≤A)
    (F:actualNewtonScalarHolderBound α A f) (Sf:tsupport f⊆closedBall (0:SpaceModel) S)
    (r:ℕ→ℝ) (r0:∀n,0<r n) (r1:∀n,r n≤1) (rt:Tendsto r atTop (𝓝 0)) :
    ContDiff ℝ 2 (graphNewtonConvolution f) ∧
      (∀i:Ix3,graphDir (endUnitAxis i) (graphNewtonConvolution f)=
        fun x=>∫ y,graphNewtonGradient y i*f (x-y)) ∧
      (∀i j:Ix3,graphDir (endUnitAxis i) (graphDir (endUnitAxis j) (graphNewtonConvolution f))=
        fun x=>actualNewtonCompensatedHessian f x i j) ∧
      ∀x,graphNewtonScalarLaplace (graphNewtonConvolution f) x=f x := by
  let U := fun n=>actualNewtonSmoothDatum f (r n)
  let N := fun n=>graphNewtonConvolution (U n)
  let g := graphNewtonConvolution f
  let G (i:Ix3) (x:SpaceModel) := ∫ y,graphNewtonGradient y i*f (x-y)
  let H (i j:Ix3) (x:SpaceModel) := actualNewtonCompensatedHessian f x i j
  have fC := actualNewton_scalarHolder_continuous f α A a0 F.2
  have P (n:ℕ) := actualNewton_mollifier_true_datum_bounds f fC (r n) S A (r0 n) Sf F.1
  have Us (n:ℕ) : ContDiff ℝ ∞ (U n) := (P n).1
  have Uc (n:ℕ) : HasCompactSupport (U n) := (P n).2.1
  have Supp (n:ℕ) : tsupport (U n)⊆closedBall (0:SpaceModel) (S+1) :=
    (P n).2.2.1.trans (closedBall_subset_closedBall (by linarith only [r1 n]))
  have fb : tsupport f⊆closedBall (0:SpaceModel) (S+1) :=
    Sf.trans (closedBall_subset_closedBall (by linarith))
  have UZ (n:ℕ) (x:SpaceModel) (X:S+1<‖x‖) : U n x=0 :=
    image_eq_zero_of_notMem_tsupport (fun h=>
      (not_le_of_gt X) (by simpa only [mem_closedBall,dist_zero_right] using Supp n h))
  have fZ (x:SpaceModel) (X:S+1<‖x‖) : f x=0 :=
    image_eq_zero_of_notMem_tsupport (fun h=>
      (not_le_of_gt X) (by simpa only [mem_closedBall,dist_zero_right] using fb h))
  have UC (n:ℕ) : actualNewtonScalarHolderBound α A (U n) :=
    ⟨(P n).2.2.2,actualNewton_mollifier_Holder f fC α A (r n) F.2⟩
  have Ns (n:ℕ) : ContDiff ℝ ∞ (N n) :=
    actualNewton_convolution_smooth _ (Uc n) (Us n)
  let δ (n:ℕ) : ℝ := A*(r n)^α
  have δ0 (n:ℕ) : 0≤δ n := mul_nonneg A0 (Real.rpow_nonneg (r0 n).le α)
  have Uclose (n:ℕ) (x:SpaceModel) : |U n x-f x|≤δ n :=
    actualNewton_mollifier_uniform_approximation f fC α A (r n) (r0 n).le a0.le A0 F.2 x
  have δt : Tendsto δ atTop (𝓝 0) := by
    have T := (rt.rpow_const (Or.inr a0.le)).const_mul A
    simpa only [δ,Real.zero_rpow a0.ne',mul_zero] using T
  have kernelPt (K:SpaceModel→ℝ) (KL:LocallyIntegrable K volume) (x:SpaceModel) :
      Tendsto (fun n=>∫ y,K y*U n (x-y)) atTop (𝓝 (∫ y,K y*f (x-y))) :=
    norm_actual_same_compact_kernel_point_limit K KL U f (S+1) A A0
      (fun n=>(Us n).continuous.measurable) fC.measurable (fun n=>(UC n).1) F.1
      UZ fZ δ δ0 δt Uclose x
  have V (x:SpaceModel) : Tendsto (fun n=>N n x) atTop (𝓝 (g x)) :=
    kernelPt graphNewtonPotential actualNewton_potential_locally_integrable x
  have Gpt (i:Ix3) (x:SpaceModel) :
      Tendsto (fun n=>graphDir (endUnitAxis i) (N n) x) atTop (𝓝 (G i x)) := by
    apply (kernelPt (fun y=>graphNewtonGradient y i) (actualNewton_gradient_locally_integrable i) x).congr'
    exact Eventually.of_forall (fun n=>
      (actualNewton_convolution_first_same_source (U n) (Us n) (Uc n) x i).symm)
  have Nj (n:ℕ) (x:SpaceModel) (i j:Ix3) :
      graphDir (endUnitAxis i) (graphDir (endUnitAxis j) (N n)) x=
        actualNewtonCompensatedHessian (U n) x i j :=
    actualNewton_convolution_Hessian_same_source (U n) (Us n) (Uc n) x i j
  have Hpt (i j:Ix3) (x:SpaceModel) :
      Tendsto (fun n=>graphDir (endUnitAxis i) (graphDir (endUnitAxis j) (N n)) x)
        atTop (𝓝 (H i j x)) :=
    (actualNewton_compensated_mollified_tendsto_same f fC α A A S a0 A0 A0 F.1 F.2 Sf r
      r0 r1 rt x i j).congr' (Eventually.of_forall (fun n=>(Nj n x i j).symm))
  obtain ⟨D,D0,DB⟩ := actualNewton_fixed_support_bounded_Holder_matrix (S+1) α a0 a1
  have Hu (n:ℕ) := DB (U n) A A0 (UC n) (Supp n)
  have Hv := DB f A A0 F fb
  have Hc (i j:Ix3) : Continuous (H i j) :=
    actualNewton_scalarHolder_continuous _ α (D*A) a0 (fun x y=>Hv.2 x y i j)
  have HC (i j:Ix3) (Q:Set SpaceModel) (Qc:IsCompact Q) :
      TendstoUniformlyOn (fun n=>graphDir (endUnitAxis i) (graphDir (endUnitAxis j) (N n)))
        (H i j) atTop Q := by
    apply norm_actual_same_Holder_jets_compact_uniform _ _ (D*A) α (mul_nonneg D0 A0) a0 (Hpt i j) _ _ Qc
    intro n x y
    rw [Real.dist_eq,dist_eq_norm,Nj,Nj]
    exact (Hu n).2 x y i j
  let B := ∑ i:Ix3,‖normActualEuclideanAxisProjection i‖*(D*A)
  have B0 : 0≤B := Finset.sum_nonneg (fun _ _=>by positivity)
  have GS (n:ℕ) (j:Ix3) : Differentiable ℝ (graphDir (endUnitAxis j) (N n)) :=
    (((Ns n).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
  have M (n:ℕ) (j:Ix3) (x:SpaceModel) :
      ‖fderiv ℝ (graphDir (endUnitAxis j) (N n)) x‖≤B := by
    let L := fderiv ℝ (graphDir (endUnitAxis j) (N n)) x
    change ‖L‖≤B
    rw [←norm_actual_axis_covector_reads_same_CLM L]
    unfold normActualAxisCovector B
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro i _
    rw [norm_smul,Real.norm_eq_abs]
    have T := (Hu n).1 x i j
    rw [←Nj n x i j] at T
    change |L (endUnitAxis i)|≤D*A at T
    exact (mul_le_mul_of_nonneg_right T (norm_nonneg _)).trans_eq (mul_comm _ _)
  have GC (i:Ix3) (Q:Set SpaceModel) (Qs:IsCompact Q) :
      TendstoUniformlyOn (fun n=>graphDir (endUnitAxis i) (N n)) (G i) atTop Q := by
    apply norm_actual_same_Holder_jets_compact_uniform _ _ B 1 B0 zero_lt_one (Gpt i) _ _ Qs
    intro n x y
    rw [Real.rpow_one,Real.dist_eq,dist_eq_norm]
    rw [abs_sub_comm,norm_sub_rev]
    exact (convex_univ : Convex ℝ (univ:Set SpaceModel)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _=>GS n i z) (fun z _=>M n i z) (mem_univ x) (mem_univ y)
  obtain ⟨Reg,F1,F2⟩ := norm_actual_same_functions_C2_from_compact_axis_limits N g G H
    (fun n=>(Ns n).of_le (by simp)) V GC HC Hc
  refine ⟨Reg,F1,F2,?_⟩
  intro x
  have T := tendsto_finsetSum (s:=(Finset.univ:Finset Ix3)) (fun i _=>Hpt i i x)
  have R (n:ℕ) : (∑ i:Ix3,graphDir (endUnitAxis i) (graphDir (endUnitAxis i) (N n)) x)=U n x :=
    actualNewton_convolution_solves_laplace (U n) (Us n) (Uc n) x
  simp_rw [R] at T
  have L : Tendsto (fun n=>U n x) atTop (𝓝 (f x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε E
    filter_upwards [δt (Iio_mem_nhds E)] with n hn
    rw [Real.dist_eq]
    exact (Uclose n x).trans_lt hn
  unfold graphNewtonScalarLaplace
  have Y : (∑ i:Ix3,graphDir (endUnitAxis i) (graphDir (endUnitAxis i) g) x)=∑ i:Ix3,H i i x :=
    Finset.sum_congr rfl (fun i _=>congrFun (F2 i i) x)
  exact Y.trans (tendsto_nhds_unique T L)

end
end EMClassification
#print axioms EMClassification.norm_actual_same_compact_Holder_Newton_full_derivative_receipt
