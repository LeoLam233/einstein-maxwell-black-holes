import INPUT_FOUNDATION
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! All real derivatives of the same reciprocal Euclidean
radius scale with their true homogeneous degree, including
the actual mixed second derivatives used by the MP AF cut. -/
namespace EMClassification.ConverseGlue
open Set Function Filter
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

private def actualRealDilationCLE {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a:ℝ) (A:a≠0) : E≃L[ℝ]E where
  toFun x:=a • x
  invFun x:=a⁻¹ • x
  left_inv x:=by
    change a⁻¹ • (a • x)=x
    rw [smul_smul,inv_mul_cancel₀ A,one_smul]
  right_inv x:=by
    change a • (a⁻¹ • x)=x
    rw [smul_smul,mul_inv_cancel₀ A,one_smul]
  map_add' _ _:=smul_add _ _ _
  map_smul' _ _:=smul_comm _ _ _
  continuous_toFun:=continuous_const.smul continuous_id
  continuous_invFun:=continuous_const.smul continuous_id

theorem actual_iterated_native_frechet_dilation
    {E G:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f:E→G) (a:ℝ) (A:a≠0) (n:ℕ) (x:E) :
    iteratedFDeriv ℝ n (fun z=>f (a • z)) x=(a^n) • iteratedFDeriv ℝ n f (a • x) := by
  let L:E≃L[ℝ]E:=actualRealDilationCLE a A
  have R:= L.iteratedFDerivWithin_comp_right f (s:=(univ:Set E)) uniqueDiffOn_univ
    (x:=x) (mem_univ (L x)) n
  rw [preimage_univ,iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at R
  change iteratedFDeriv ℝ n (f ∘ L) x=_
  rw [R]
  ext v
  change (iteratedFDeriv ℝ n f (a • x)) (fun i=>a • v i)=
    a^n • (iteratedFDeriv ℝ n f (a • x)) v
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (iteratedFDeriv ℝ n f (a • x)).map_smul_univ (fun _=>a) v

theorem actual_reciprocal_Euclidean_radius_iterated_correct_homogeneity
    (a:ℝ) (A:0<a) (n:ℕ) (x:SpaceModel) :
    (a^n) • iteratedFDeriv ℝ n (fun y:SpaceModel=>‖y‖⁻¹) (a • x)=
      a⁻¹ • iteratedFDeriv ℝ n (fun y:SpaceModel=>‖y‖⁻¹) x := by
  let f:=fun y:SpaceModel=>‖y‖⁻¹
  let D:ℝ≃L[ℝ]ℝ:=actualRealDilationCLE a⁻¹ (inv_ne_zero A.ne')
  have F :(fun y:SpaceModel=>f (a • y))=D∘f := by
    funext y
    change ‖a • y‖⁻¹=a⁻¹*‖y‖⁻¹
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos A,mul_inv_rev, mul_comm]
  calc
    _ = iteratedFDeriv ℝ n (fun y=>f (a • y)) x :=
      (actual_iterated_native_frechet_dilation f a A.ne' n x).symm
    _ = iteratedFDeriv ℝ n (D∘f) x := congrArg (fun h=>iteratedFDeriv ℝ n h x) F
    _ = _ := D.iteratedFDeriv_comp_left

theorem actual_reciprocal_Euclidean_radius_all_derivatives_size (n:ℕ) :
    ∃C>0,∀x:SpaceModel,x≠0→
      ‖iteratedFDeriv ℝ n (fun y:SpaceModel=>‖y‖⁻¹) x‖≤C/(‖x‖^(n+1)) := by
  let f := fun y:SpaceModel=>‖y‖⁻¹
  let U : Set SpaceModel:={0}ᶜ
  let K := Metric.sphere (0:SpaceModel) 1
  have Us : IsOpen U:=isClosed_singleton.isOpen_compl
  have Ks : K⊆U := by
    intro x X X0
    have H : ‖x‖=1:=by
      change x∈Metric.sphere (0:SpaceModel) 1 at X
      simpa only [Metric.mem_sphere,dist_zero_right] using X
    have X₀:x=0:=X0
    rw [X₀,norm_zero] at H
    exact zero_ne_one H
  have Cs : ContDiffOn ℝ ∞ f U:=by
    intro x X
    have X0:x≠0:=X
    have C : ContDiffAt ℝ ∞ norm x := contDiffAt_norm ℝ X0
    have V : ContDiffAt ℝ ∞ f x := by
      show ContDiffAt ℝ ∞ (fun y:SpaceModel=>‖y‖⁻¹) x
      have N := (norm_pos_iff.mpr X0).ne'
      rw [show (fun y:SpaceModel=>‖y‖⁻¹)=(fun _=> (1:ℝ))/norm by funext y; exact (one_div ‖y‖).symm]
      exact contDiffAt_const.div C N
    exact V.contDiffWithinAt
  have D := (ContinuousOn.continuousOn_iteratedFDeriv Cs Us (show (n:ℕ∞ω)≤∞ by simp)).norm.mono Ks
  obtain ⟨b,B⟩:=(isCompact_sphere (0:SpaceModel) 1).bddAbove_image D
  let C:=max 1 b
  refine ⟨C,zero_lt_one.trans_le (le_max_left _ _),fun x X=>?_⟩
  let a:=‖x‖
  have A:0<a:=norm_pos_iff.mpr X
  let y:=a⁻¹ • x
  have yK:y∈K := by
    change dist (a⁻¹ • x) 0=1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr A)]
    exact inv_mul_cancel₀ A.ne'
  have ay:a • y=x:=by rw [smul_smul,mul_inv_cancel₀ A.ne',one_smul]
  have J := congrArg norm (actual_reciprocal_Euclidean_radius_iterated_correct_homogeneity a A n y)
  rw [ay,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg A.le _),
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr A)] at J
  have BY : ‖iteratedFDeriv ℝ n f y‖≤C:=(B (mem_image_of_mem _ yK)).trans (le_max_right _ _)
  change ‖iteratedFDeriv ℝ n f x‖≤C/(a^(n+1))
  apply (le_div_iff₀ (pow_pos A _)).2
  rw [pow_succ,←mul_assoc,mul_comm ‖iteratedFDeriv ℝ n f x‖,J]
  calc
    a⁻¹ * ‖iteratedFDeriv ℝ n f y‖ * a = ‖iteratedFDeriv ℝ n f y‖ := by
      rw [mul_comm a⁻¹ _,mul_assoc,inv_mul_cancel₀ A.ne',mul_one]
    _≤C:=BY

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_iterated_native_frechet_dilation
#print axioms EMClassification.ConverseGlue.actual_reciprocal_Euclidean_radius_iterated_correct_homogeneity
#print axioms EMClassification.ConverseGlue.actual_reciprocal_Euclidean_radius_all_derivatives_size
