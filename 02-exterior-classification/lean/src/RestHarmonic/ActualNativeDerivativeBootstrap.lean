import integration_tod3.RestActualNativeSystemIteration

/-! At each finite order the same fields, after an exact physical
quarter-dilation, are augmented by their genuine first derivatives.
Smallness required at later levels scales by fixed constants only. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 SpinClifford
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
universe u

def RestFiniteUnitC1 {I : Type*} (u : I→SpaceModel→ℝ) (M : ℝ) : Prop :=
  ∀ i x,x∈ball (0:SpaceModel) 1→|u i x|≤M∧∀ a : Ix3,|graphDir (endUnitAxis a) (u i) x|≤M

theorem rest_actual_Hessian_slot_le_combined
    {I : Type*} [Fintype I] (f : I→SpaceModel→ℝ) (x : SpaceModel) (i : I) (a b : Ix3) :
    |graphCoreHessian (f i) x a b|≤restCombinedFieldHessianSize f x := by
  classical
  unfold restCombinedFieldHessianSize
  have J (i : I) : 0≤actualGraphFullHessianSize (f i) x := by
    unfold actualGraphFullHessianSize
    exact Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>abs_nonneg _))
  exact (actualGraph_fullHessian_size_bounds_slot (f i) x a b).trans
    (Finset.single_le_sum (fun i _=>J i) (Finset.mem_univ i))

theorem rest_actual_native_system_has_fixed_C1_to_Hessian
    {I : Type*} [Fintype I] (P : RestFiniteNativeSystem I) :
    ∃ e>0,∃ K≥0,∀ (u : I→SpaceModel→ℝ) (M : ℝ),0≤M→M≤e→
      RestFiniteNativeSolution P (ball 0 2) u→RestFiniteUnitC1 u M→
      ∀ x∈ball (0:SpaceModel) (1/2),restCombinedFieldHessianSize u x≤K*M := by
  obtain ⟨δ,δ0,B,B1,_,HB⟩ := rest_actual_finite_local_coefficient_budget P.domain P.openDomain
    P.zeroDomain P.principal P.source P.principalSmooth P.sourceSmooth P.flatPrincipal
  obtain ⟨e,e0,K,K0,E⟩ := rest_actual_normalized_annular_Hessian_finite_native
    P.principal P.source (1/2) δ B (by norm_num) (by norm_num) δ0 B1 HB
  refine ⟨e,e0,K,K0,?_⟩
  intro u M M0 Me S C
  have sub : ball (0:SpaceModel) 1⊆ball 0 2 := ball_subset_ball (by norm_num)
  exact E 0 u M M0 Me (fun i=>(S.smooth i).of_le (by simp)) (fun x hx=>S.sameSymmetry x (sub hx))
    (fun i x hx=>(C i x hx).1) (fun i x hx=>(C i x hx).2)
    (fun i x hx=>S.equation x (sub hx) i)

theorem rest_actual_one_quarter_maps_inner_and_outer :
    MapsTo (restScaledAnnularMap (0:SpaceModel) (1/4)) (ball 0 2) (ball 0 (1/2)) := by
  intro x hx
  have d : ‖x‖<2 := by simpa only [mem_ball,dist_zero_right] using hx
  change dist (0+(1/4:ℝ) • x) 0 < 1/2
  rw [zero_add,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/4:ℝ))]
  linarith

theorem rest_actual_native_C1_to_quarter_augmented_C1
    {I : Type*} [Fintype I] (P : RestFiniteNativeSystem I) (u : I→SpaceModel→ℝ)
    (M K : ℝ) (M0 : 0≤M) (K0 : 0≤K)
    (S : RestFiniteNativeSolution P (ball 0 2) u) (C : RestFiniteUnitC1 u M)
    (H : ∀ x∈ball (0:SpaceModel) (1/2),restCombinedFieldHessianSize u x≤K*M) :
    let v := fun i=>restUncenteredAnnularScalar (restNativeAugment u i) 0 (1/4)
    RestFiniteNativeSolution P.augment (ball 0 2) v ∧ RestFiniteUnitC1 v ((1+K)*M) := by
  let φ := restScaledAnnularMap (0:SpaceModel) (1/4)
  let U := ball (0:SpaceModel) 2
  let v := fun i=>restUncenteredAnnularScalar (restNativeAugment u i) 0 (1/4)
  have map : MapsTo φ U U := fun _ hx=>ball_subset_ball (by norm_num : (1/2:ℝ)≤2)
    (rest_actual_one_quarter_maps_inner_and_outer hx)
  have T := S.augment
  refine ⟨T.physical_affine U isOpen_ball 0 (1/4) map,?_⟩
  intro j x hx
  have hx2 : x∈U := ball_subset_ball (by norm_num : (1:ℝ)≤2) hx
  have y := rest_actual_one_quarter_maps_inner_and_outer hx2
  have y1 : φ x∈ball 0 1 := ball_subset_ball (by norm_num : (1/2:ℝ)≤1) y
  have dy := ((T.smooth j (φ x) (map hx2)).contDiffAt (isOpen_ball.mem_nhds (map hx2))).differentiableAt
    (by simp)
  have deriv (a : Ix3) : graphDir (endUnitAxis a) (v j) x=
      (1/4)*graphDir (endUnitAxis a) (restNativeAugment u j) (φ x) :=
    rest_actual_uncentered_annular_direction (restNativeAugment u j) 0 x _ (1/4) dy
  have small (b : ℝ) (hb : |b|≤(1+K)*M) : |(1/4:ℝ)*b|≤(1+K)*M := by
    rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(1/4:ℝ))]
    nlinarith only [abs_nonneg b,hb]
  constructor
  · cases j with
    | inl i =>
      change |u i (φ x)|≤(1+K)*M
      exact (C i _ y1).1.trans (by nlinarith only [mul_nonneg M0 K0])
    | inr bi =>
      change |graphDir (endUnitAxis bi.1) (u bi.2) (φ x)|≤(1+K)*M
      exact ((C bi.2 _ y1).2 bi.1).trans (by nlinarith only [mul_nonneg M0 K0])
  · intro a
    rw [deriv]
    apply small
    cases j with
    | inl i =>
      change |graphDir (endUnitAxis a) (u i) (φ x)|≤(1+K)*M
      exact ((C i _ y1).2 a).trans (by nlinarith only [mul_nonneg M0 K0])
    | inr bi =>
      change |graphCoreHessian (u bi.2) (φ x) a bi.1|≤(1+K)*M
      exact ((rest_actual_Hessian_slot_le_combined u (φ x) bi.2 a bi.1).trans (H _ y)).trans (by nlinarith only [M0])

theorem rest_actual_native_all_fixed_Cartesian_derivatives_at_center :
    ∀ (n : ℕ) (I : Type u) [Fintype I] (P : RestFiniteNativeSystem I),
      ∃ e>0,∃ K≥0,∀ (u : I→SpaceModel→ℝ) (M : ℝ),0≤M→M≤e→
        RestFiniteNativeSolution P (ball 0 2) u→RestFiniteUnitC1 u M→
        ∀ i (dirs : List Ix3),dirs.length≤n→|restTrueCartesianIterated dirs (u i) 0|≤K*M := by
  intro n
  induction n with
  | zero =>
    intro I _ P
    refine ⟨1,by norm_num,1,by norm_num,?_⟩
    intro u M _ _ _ C i dirs D
    have E : dirs=[] := List.length_eq_zero_iff.mp (Nat.le_zero.mp D)
    rw [E,one_mul]
    exact (C i 0 (mem_ball_self (by norm_num))).1
  | succ n ih =>
    intro I _ P
    obtain ⟨e,e0,H,H0,B⟩ := rest_actual_native_system_has_fixed_C1_to_Hessian P
    obtain ⟨δ,δ0,J,J0,N⟩ := ih (RestNativeAugmented I) P.augment
    let E := min e (δ/(1+H))
    have hp : 0<1+H := by linarith
    have E0 : 0<E := lt_min e0 (div_pos δ0 hp)
    let K := max 1 ((4:ℝ)^n*J*(1+H))
    have K0 : 0≤K := zero_le_one.trans (le_max_left _ _)
    refine ⟨E,E0,K,K0,?_⟩
    intro u M M0 ME Psol C i dirs len
    let v := fun j=>restUncenteredAnnularScalar (restNativeAugment u j) 0 (1/4)
    have Hbound := B u M M0 (ME.trans (min_le_left _ _)) Psol C
    obtain ⟨Vsol,Vbound⟩ := rest_actual_native_C1_to_quarter_augmented_C1 P u M H M0 H0 Psol C Hbound
    have Mδ : (1+H)*M≤δ := by
      have m := (le_div_iff₀ hp).mp (ME.trans (min_le_right _ _))
      rwa [mul_comm]
    have VS := N v ((1+H)*M) (mul_nonneg hp.le M0) Mδ Vsol Vbound
    cases er : dirs.reverse with
    | nil =>
      have h : dirs=[] := by
        have h := congrArg List.reverse er
        simpa only [List.reverse_reverse,List.reverse_nil] using h
      rw [h]
      exact ((C i 0 (mem_ball_self (by norm_num))).1).trans
        ((one_mul M).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) M0))
    | cons d rev =>
      let tail := rev.reverse
      have h : dirs=tail++[d] := by
        have h := congrArg List.reverse er
        simpa only [List.reverse_reverse,List.reverse_cons] using h
      have len' : tail.length≤n := by
        rw [h,List.length_append] at len
        simpa only [List.length_singleton,Nat.add_le_add_iff_right] using len
      have f := rest_actual_repeated_Cartesian_derivative_on_true_affine_germ
        (ball 0 2) (ball 0 2) isOpen_ball isOpen_ball (restNativeAugment u (.inr (d,i)))
        (Psol.augment.smooth (.inr (d,i))) 0 (1/4)
        (fun _ hx=>ball_subset_ball (by norm_num : (1/2:ℝ)≤2) (rest_actual_one_quarter_maps_inner_and_outer hx))
        tail 0 (mem_ball_self (by norm_num))
      have hzero : restScaledAnnularMap (0:SpaceModel) (1/4) 0=0 := by simp [restScaledAnnularMap]
      rw [hzero] at f
      have g := VS (.inr (d,i)) tail len'
      change |restTrueCartesianIterated tail (restUncenteredAnnularScalar (restNativeAugment u (.inr (d,i))) 0 (1/4)) 0|≤_ at g
      rw [f,abs_mul,abs_of_nonneg (by positivity : 0≤(1/4:ℝ)^tail.length)] at g
      have pp : (0:ℝ)<(1/4:ℝ)^tail.length := by positivity
      have h' : |restTrueCartesianIterated tail (restNativeAugment u (.inr (d,i))) 0|≤
          (J*((1+H)*M))/((1/4:ℝ)^tail.length) := by
        apply (le_div_iff₀ pp).2
        simpa only [mul_comm (|restTrueCartesianIterated tail (restNativeAugment u (.inr (d,i))) 0|)] using g
      have E' : (J*((1+H)*M))/((1/4:ℝ)^tail.length)=((4:ℝ)^tail.length*J*(1+H))*M := by
        rw [one_div,inv_pow,div_inv_eq_mul]
        ring
      rw [E'] at h'
      rw [h,restTrueCartesianIterated_append_one]
      refine h'.trans (mul_le_mul_of_nonneg_right ?_ M0)
      refine le_trans ?_ (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) len') J0) hp.le

#print axioms rest_actual_Hessian_slot_le_combined
#print axioms rest_actual_native_C1_to_quarter_augmented_C1
#print axioms rest_actual_native_all_fixed_Cartesian_derivatives_at_center
end
end EMClassification.Tod3.RestHarmonic
