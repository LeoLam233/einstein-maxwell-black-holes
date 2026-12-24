import TOD2_NORM_HARMONIC_ACTUAL_MOVING_C2_LAPLACE_R10
import TOD2_NORM_HARMONIC_ACTUAL_GLOBAL_UNWEIGHTED_CUTOFF_HOLDER_R3

/-! The genuine anchored non-L¹ Newton potential has a global
C² representative, and solves the real original Euclidean
Poisson equation. The only recentering is the derivative proof;
the potential remains the one originally anchored at zero. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1100000 in
theorem norm_actual_harmonic_original_anchored_global_C2_and_Laplace
    (χ:SpaceModel→ℝ) (χC:Continuous χ) (χ0:∀y,0≤χ y) (χ1:∀y,χ y≤1)
    (Supp:∀y,2<‖y‖→χ y=0) (Flat:∀y,‖y‖≤1→χ y=1)
    (δ α L A:ℝ) (δ0:0<δ) (δ1:δ<1) (a0:0<α) (a1:α<1) (L0:0≤L) (A0:0≤A)
    (χH:∀y z,|χ y-χ z|≤L*‖y-z‖^α)
    (r:ℕ→ℝ) (r0:∀n,0<r n) (r1:∀n,r n≤1) (rt:Tendsto r atTop (𝓝 0))
    (f:SpaceModel→ℝ) (HF:NormHarmonicSourcePrice (1+δ) α A f) :
    let K := normActualHarmonicAnchoredNewton f
    ContDiff ℝ 2 K ∧ ∀x,graphNewtonScalarLaplace K x=f x := by
  let K := normActualHarmonicAnchoredNewton f
  let R := fun x=>normHarmonicRadius x/8
  let O := fun x=>{z:SpaceModel|‖z‖<R x/4}
  have R0 (x:SpaceModel) : 0<R x := div_pos (norm_harmonic_radius_positive x) (by norm_num)
  have o (x:SpaceModel) : IsOpen (O x) := isOpen_lt continuous_norm continuous_const
  have O0 (x:SpaceModel) : (0:SpaceModel)∈O x := by change ‖(0:SpaceModel)‖<R x/4; rw [norm_zero];exact div_pos (R0 x) (by norm_num)
  have Fc := norm_actual_harmonic_weighted_source_continuous f (1+δ) α A
    (by linarith only [δ0]) a0 A0 HF
  have F := norm_actual_Holder_price_implies_global_scalar_Holder f (1+δ) α A
    (by linarith only [δ0]) a0.le A0 HF
  have Bχ (y:SpaceModel) : |χ y|≤1 := by rw [abs_of_nonneg (χ0 y)];exact χ1 y
  have AtCenter (x:SpaceModel) : ContDiffOn ℝ 2 (fun z=>K (x+z)) (O x) ∧
      ∀z∈O x,graphNewtonScalarLaplace (fun q=>K (x+q)) z=f (x+z) := by
    let ell := fun y:SpaceModel=>(R x)⁻¹ • (y-x)
    let χx := χ ∘ ell
    let u := normActualCenteredNewtonSource χ f x (R x)
    have lC : Continuous ell := by unfold ell;fun_prop
    have U : Continuous u := (χC.comp lC).mul Fc
    have P (y:SpaceModel) (Y:‖y‖≤R x) : χx (x+y)=1 := by
      apply Flat
      change ‖(R x)⁻¹ • ((x+y)-x)‖≤1
      rw [show x+y-x=y by abel,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (R0 x).le),
        ←div_eq_inv_mul]
      exact (div_le_one (R0 x)).2 Y
    have S := norm_actual_centered_Newton_compact_support χ f x _ (R0 x) Supp
    obtain ⟨B,B0,Bu,Bs⟩ := norm_actual_original_center_cutoff_compact_Holder χ f x (R x)
      α A L (R0 x) a0.le A0 L0 Bχ Supp χH F
    have T := norm_actual_same_compact_Holder_Newton_full_derivative_receipt u (‖x‖+2*R x)
      α B a0 a1 B0 Bu Bs r r0 r1 rt
    exact norm_actual_harmonic_original_anchored_moving_C2_Laplace f χx x (R x) δ A (R0 x) δ0 δ1 A0
      Fc.measurable HF.1 (χC.comp lC).measurable (fun y=>χ0 (ell y)) (fun y=>χ1 (ell y))
      P U S T.1 T.2.2.2
  have KC : ContDiff ℝ 2 K := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have H : ContDiffAt ℝ 2 (fun z=>K (x+z)) (0:SpaceModel) :=
      (AtCenter x).1.contDiffAt ((o x).mem_nhds (O0 x))
    have G : ContDiffAt ℝ 2 (fun y:SpaceModel=>y-x) x := contDiffAt_id.sub contDiffAt_const
    have H' : ContDiffAt ℝ 2 (fun z=>K (x+z)) (x-x) := by simpa only [sub_self] using H
    have L : ContDiffAt ℝ 2 ((fun z=>K (x+z)) ∘ (fun y:SpaceModel=>y-x)) x :=
      ContDiffAt.comp (f:=fun y:SpaceModel=>y-x) x H' G
    have E : (fun z=>K (x+z)) ∘ (fun y=>y-x)=K := by
      funext y
      change K (x+(y-x))=K y
      rw [show x+(y-x)=y by abel]
    rwa [E] at L
  refine ⟨KC,?_⟩
  intro x
  let u := fun z=>K (x+z)
  have UC : ContDiff ℝ 2 u := KC.comp (contDiff_const.add contDiff_id)
  have e : K ∘ normActualNewtonSpatialDilate x 1=fun z=>(1:ℝ)^2*u z := by
    funext z
    simp only [Function.comp_apply,normActualNewtonSpatialDilate,u,one_smul,one_pow,one_mul]
  have R' : graphNewtonScalarLaplace K x=graphNewtonScalarLaplace u 0 := by
    unfold graphNewtonScalarLaplace
    apply Finset.sum_congr rfl
    intro i _
    simpa only [normActualNewtonSpatialDilate,smul_zero,add_zero] using
      norm_actual_Newton_affine_same_Hessian_axis K u x 1 one_pos KC UC e 0 i i
  rw [R']
  simpa only [u,add_zero] using (AtCenter x).2 0 (O0 x)

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_original_anchored_global_C2_and_Laplace
