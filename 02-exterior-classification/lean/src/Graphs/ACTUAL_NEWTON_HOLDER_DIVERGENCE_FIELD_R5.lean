import TOD4_SCHAUDER_ACTUAL_NEWTON_COMPACT_KERNEL_LIMIT_R3
import TOD4_SCHAUDER_NEWTON_ACTUAL_HOLDER_STRONG_L2_R2
import TOD4_SCHAUDER_ACTUAL_NEWTON_HOLDER_OPERATOR
import TOD4_GRAPH_ACTUAL_COMPACT_POINTWISE_HOLDER_TO_UNIFORM_R2
import TOD4_GRAPH_ACTUAL_LOCAL_SLOPE_UNIFORM_DERIVATIVE_LIMIT_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_READ_C1_SLOPES_R4

/-! A true signed local scalar source can be kept as a vector
divergence, without ever differentiating that Hölder scalar.
The vector is the actual Newton gradient, and its classical
derivatives are the same compensated Newton Hessian slots. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphNewtonDivergenceField (f : SpaceModel→ℝ) (j : Ix3) (x : SpaceModel) : ℝ :=
  ∫ y,graphNewtonGradient y j*f (x-y)

set_option maxHeartbeats 1650000 in
theorem actualGraph_same_compact_Holder_newton_divergence_field
    (f : SpaceModel→ℝ) (S α C : ℝ) (hS : 0<S) (α₀ : 0<α) (α₁ : α<1) (hC : 0≤C)
    (fH : actualNewtonScalarHolderBound α C f)
    (fs : tsupport f⊆closedBall (0:SpaceModel) S) :
    let V := actualGraphNewtonDivergenceField f
    (∀ j,ContDiff ℝ 1 (V j)) ∧
    (∀ x i j,graphDir (endUnitAxis i) (V j) x=actualNewtonCompensatedHessian f x i j) ∧
    (∀ x,(∑ i : Ix3,graphDir (endUnitAxis i) (V i) x)=f x) ∧
    ∃ B≥0,actualNewtonHolderMatrixBound α B (fun x i j=>graphDir (endUnitAxis i) (V j) x) := by
  intro V
  have fc := actualNewton_scalarHolder_continuous f α C α₀ fH.2
  let r := fun n : ℕ=>1/((n:ℝ)+1)
  have p (n : ℕ) : 0<r n := by dsimp [r]; positivity
  have p₁ (n : ℕ) : r n≤1 := by
    dsimp [r]
    exact (div_le_iff₀ (show 0<(n:ℝ)+1 by positivity)).mpr (by have h : (0:ℝ)≤n := Nat.cast_nonneg n; linarith)
  have pr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let fₙ := fun n=>actualNewtonSmoothDatum f (r n)
  have hf (n : ℕ) := actualNewton_mollifier_true_datum_bounds f fc (r n) S C (p n) fs fH.1
  have hf₁ (n : ℕ) : tsupport (fₙ n)⊆closedBall (0:SpaceModel) (S+1) :=
    (hf n).2.2.1.trans (closedBall_subset_closedBall (add_le_add_right (p₁ n) S))
  have sourcePoint (x : SpaceModel) : Tendsto (fun n=>fₙ n x) atTop (𝓝 (f x)) := by
    have T : Tendsto (fun n=>C*(r n)^α) atTop (𝓝 0) := by
      have q := ((continuous_id.continuousAt (x:=(0:ℝ))).rpow_const (Or.inr α₀.le)).tendsto.comp pr
      simpa only [id_eq,Function.comp_apply,Real.zero_rpow α₀.ne',mul_zero] using q.const_mul C
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [T (Iio_mem_nhds hε)] with n hn
    rw [Real.dist_eq]
    exact (actualNewton_mollifier_uniform_approximation f fc α C (r n) (p n).le α₀.le hC fH.2 x).trans_lt hn
  let Ψ := fun n=>graphNewtonConvolution (fₙ n)
  have Ψs (n : ℕ) : ContDiff ℝ ∞ (Ψ n) := actualNewton_convolution_smooth _ (hf n).2.1 (hf n).1
  let v := fun j n=>graphDir (endUnitAxis j) (Ψ n)
  let W := fun n x=>graphCoreHessian (Ψ n) x
  let H := actualNewtonCompensatedHessian f
  have Vlim (j : Ix3) (x : SpaceModel) : Tendsto (fun n=>v j n x) atTop (𝓝 (V j x)) := by
    have E := actualNewton_fixed_compact_kernel_pointwise_limit (fun y=>graphNewtonGradient y j)
      (actualNewton_gradient_locally_integrable j) fₙ f (S+1) C (by positivity) hC
      (fun n=>(hf n).1.continuous) hf₁ (fun n=>(hf n).2.2.2) sourcePoint x
    exact E.congr' (Eventually.of_forall (fun n=>
      (actualNewton_convolution_first_same_source (fₙ n) (hf n).1 (hf n).2.1 x j).symm))
  have Wlim (i j : Ix3) (x : SpaceModel) : Tendsto (fun n=>W n x i j) atTop (𝓝 (H x i j)) := by
    have E := actualNewton_compensated_mollified_tendsto_same f fc α C C S α₀ hC hC
      fH.1 fH.2 fs r p p₁ pr x i j
    exact E.congr' (Eventually.of_forall (fun n=>
      (actualNewton_convolution_Hessian_same_source (fₙ n) (hf n).1 (hf n).2.1 x i j).symm))
  obtain ⟨D,D₀,paid⟩ := actualNewton_fixed_support_bounded_Holder_matrix (S+1) α α₀ α₁
  have BH : actualNewtonHolderMatrixBound α (D*C) H := paid f C hC fH
    (fs.trans (closedBall_subset_closedBall (by linarith)))
  have BW (n : ℕ) : actualNewtonHolderMatrixBound α (D*C) (W n) := by
    have h := paid (fₙ n) C hC ⟨(hf n).2.2.2,fun x y=>actualNewton_mollifier_Holder f fc α C (r n) fH.2 x y⟩
      (hf₁ n)
    have E : W n=actualNewtonCompensatedHessian (fₙ n) := by
      funext x i j
      exact actualNewton_convolution_Hessian_same_source (fₙ n) (hf n).1 (hf n).2.1 x i j
    rwa [E]
  have Ud (j : Ix3) (x : SpaceModel) :
      HasFDerivAt (V j) (actualGraphDerivativeAssemble (fun y i=>H y i j) x) x := by
    let O : Opens SpaceModel := ⟨ball x 1,isOpen_ball⟩
    let K := closedBall x 1
    have inc : (O : Set SpaceModel)⊆K := ball_subset_closedBall
    have U (i : Ix3) : TendstoUniformlyOn (fun n y=>W n y i j) (fun y=>H y i j) atTop O := by
      have T := actualGraph_simultaneous_Holder_pointwise_gives_uniformOn K (isCompact_closedBall x 1)
        α (D*C) α₀ (mul_nonneg D₀ hC) (fun n y=>W n y i j) (fun y=>H y i j)
        (fun n a _ b _=>by rw [dist_eq_norm]; exact (BW n).2 a b i j)
        (fun a _ b _=>by rw [dist_eq_norm]; exact BH.2 a b i j) (fun y _=>Wlim i j y)
      exact T.mono inc
    have vC (n : ℕ) : ContDiff ℝ 1 (v j n) :=
      ((Ψs n).fderiv_right (m:=1) (by simp)).clm_apply contDiff_const
    exact actualGraph_native_local_uniform_three_derivative_reads O (v j) (V j)
      (fun n y i=>W n y i j) (fun y i=>H y i j) (fun y _=>Vlim j y) U
      (fun n y _=> (vC n).contDiffAt.differentiableAt (by norm_num)) (fun _ _ _ _=>rfl) x (mem_ball_self (by norm_num))
  have reads (j : Ix3) : ContDiff ℝ 1 (V j) ∧ ∀ x i,graphDir (endUnitAxis i) (V j) x=H x i j := by
    obtain ⟨vc,vr,_,_⟩ := actualGraph_assembled_local_C1_Holder_reads (⊤ : Opens SpaceModel)
      (V j) (fun x i=>H x i j) α (D*C) α₀ (fun x _=>Ud j x)
      (fun x _ y _ i=>by rw [dist_eq_norm]; exact BH.2 x y i j)
    exact ⟨contDiffOn_univ.mp vc,fun x i=>vr x trivial i⟩
  refine ⟨fun j=>(reads j).1,fun x i j=>(reads j).2 x i,?_,D*C,mul_nonneg D₀ hC,?_⟩
  · intro x
    simp_rw [(reads _).2]
    have Wtr : Tendsto (fun n=>∑ i : Ix3,W n x i i) atTop (𝓝 (∑ i : Ix3,H x i i)) :=
      tendsto_finsetSum _ (fun i _=>Wlim i i x)
    have Dtr (n : ℕ) : (∑ i : Ix3,W n x i i)=fₙ n x := by
      exact actualNewton_convolution_solves_laplace (fₙ n) (hf n).1 (hf n).2.1 x
    exact tendsto_nhds_unique Wtr ((sourcePoint x).congr' (Eventually.of_forall (fun n=>(Dtr n).symm)))
  · have E : (fun x i j=>graphDir (endUnitAxis i) (V j) x)=H :=
      funext (fun x=>funext (fun i=>funext (fun j=>(reads j).2 x i)))
    rwa [E]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_compact_Holder_newton_divergence_field
