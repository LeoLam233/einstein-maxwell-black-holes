import integration_tod3.RestActualAnnularCenteredSchauder
import integration_tod3.RestActualAnnularQuadraticHolder

/-! First, uniformly quantitative C¹-small → C² step in the
original rest-frame argument. Weighted supremum is taken on
the same finitely many physical Hessians, not on standalone
witnesses. The local nonlinear Hölder price is M(M+B), not B². -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 SpinClifford
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def restCombinedFieldHessianSize {I : Type*} [Fintype I]
    (u : I→SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  ∑ i,actualGraphFullHessianSize (u i) x

def restAnnularBoundaryDistance (z x : SpaceModel) : ℝ :=
  1-dist x z

def restAnnularQuarterRadius (z x : SpaceModel) : ℝ :=
  restAnnularBoundaryDistance z x/4

theorem rest_combined_field_Hessian_size_nonneg {I : Type*} [Fintype I]
    (u : I→SpaceModel→ℝ) (x : SpaceModel) : 0≤restCombinedFieldHessianSize u x :=
  Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>abs_nonneg _)))

theorem rest_combined_field_Hessian_continuousOn {I : Type*} [Fintype I]
    (u : I→SpaceModel→ℝ) (z : SpaceModel)
    (C : ∀ i,ContDiffOn ℝ 2 (u i) (ball z 2)) :
    ContinuousOn (restCombinedFieldHessianSize u) (closedBall z 1) := by
  have O : closedBall z 1⊆ball z 2 := closedBall_subset_ball (by norm_num)
  unfold restCombinedFieldHessianSize actualGraphFullHessianSize
  refine continuousOn_finsetSum _ (fun i _=>continuousOn_finsetSum _ (fun a _=>continuousOn_finsetSum _ (fun b _=>?_)))
  have h₁ := actualGraph_axis_derivative_local_regular (ball z 2) isOpen_ball b (u i) 1
    (by norm_num; exact C i)
  have h₂ := actualGraph_axis_derivative_local_regular (ball z 2) isOpen_ball a
    (actualGraphAxisDerivative b (u i)) 0 (by simpa using h₁)
  exact (h₂.continuousOn.mono O).abs

set_option maxHeartbeats 1600000 in
theorem rest_actual_annular_Hessian_small_absorption
    {I : Type*} [Fintype I] (α ℓ B cU cS : ℝ)
    (α0 : 0<α) (α1 : α<1) (ℓ0 : 0<ℓ) (B0 : 0≤B) (cU0 : 0≤cU) (cS0 : 0≤cS) :
    ∃ C≥0,∃ μ>0,∀ (z : SpaceModel) (u src : I→SpaceModel→ℝ)
      (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (M : ℝ),0≤M→M≤μ→
      (∀ i,ContDiffOn ℝ 2 (u i) (ball z 2)) →
      (∀ x∈ball z 1,∀ a b,A x a b=A x b a) →
      (∀ x∈ball z 1,∀ v : SpaceModel,ℓ*‖v‖^2≤spinPhysicalQuadratic (A x) (fun i=>v i)) →
      (∀ i x,x∈ball z 1→actualNewtonMatrixContraction A (graphCoreHessian (u i)) x=src i x) →
      (∀ x∈ball z 1,∀ a b,ActualGraphLocalScalarHolderBound (ball 0 1) α B
        (fun y=>A (restScaledAnnularMap x (restAnnularQuarterRadius z x) y) a b)) →
      (∀ x∈ball z 1,∀ i y,y∈ball (0:SpaceModel) 1→
        |restScaledAnnularCentered (u i) x (restAnnularQuarterRadius z x) y|≤
          restAnnularQuarterRadius z x*cU*M) →
      (∀ S≥0,(∀ y∈ball z 1,restAnnularBoundaryDistance z y*restCombinedFieldHessianSize u y≤S) →
        ∀ x∈ball z 1,∀ i,ActualGraphLocalScalarHolderBound (ball 0 1) α
          ((restAnnularQuarterRadius z x)^2*cS*M*(M+S))
          (fun y=>(restAnnularQuarterRadius z x)^2*
            src i (restScaledAnnularMap x (restAnnularQuarterRadius z x) y))) →
      ∀ x∈ball z (1/2),restCombinedFieldHessianSize u x≤C*M := by
  obtain ⟨N,N0,Schauder⟩ := rest_actual_scaled_annular_center_Schauder α ℓ B α0 α1 ℓ0 B0
  let L : ℝ := (Fintype.card I:ℝ)*9*N
  have L0 : 0≤L := by unfold L; positivity
  let μ : ℝ := min 1 ((2*(L*cS+1))⁻¹)
  have d0 : 0<2*(L*cS+1) := by positivity
  have μ0 : 0<μ := lt_min zero_lt_one (inv_pos.mpr d0)
  let C := 4*L*(4*cU+cS)
  have C0 : 0≤C := by unfold C; positivity
  refine ⟨C,C0,μ,μ0,?_⟩
  intro z u src A M M0 Mμ hC hSym hPos hEq hA hU hS x hx
  let H := restCombinedFieldHessianSize u
  let d := restAnnularBoundaryDistance z
  let f := fun y=>d y*H y
  let V := f '' ball z 1
  have H0 (y : SpaceModel) : 0≤H y := rest_combined_field_Hessian_size_nonneg u y
  have dp (y : SpaceModel) (hy : y∈ball z 1) : 0<d y := sub_pos.mpr (mem_ball.mp hy)
  have d1 (y : SpaceModel) : d y≤1 := sub_le_self _ dist_nonneg
  rcases (isCompact_closedBall z 1).bddAbove_image (rest_combined_field_Hessian_continuousOn u z hC) with ⟨K,hK⟩
  have hKV : BddAbove V := by
    refine ⟨max K 0,?_⟩
    rintro v ⟨y,hy,rfl⟩
    have h₁ : H y≤K := hK (mem_image_of_mem H (ball_subset_closedBall hy))
    change d y*H y≤_
    exact ((mul_le_mul_of_nonneg_right (d1 y) (H0 y)).trans
      (by simpa only [one_mul] using h₁)).trans (le_max_left _ _)
  have hV : V.Nonempty := ⟨f z,mem_image_of_mem f (mem_ball_self zero_lt_one)⟩
  let S := sSup V
  have Smax (y : SpaceModel) (hy : y∈ball z 1) : d y*H y≤S :=
    le_csSup hKV (mem_image_of_mem f hy)
  have S0 : 0≤S :=
    (mul_nonneg (dp z (mem_ball_self zero_lt_one)).le (H0 z)).trans (Smax z (mem_ball_self zero_lt_one))
  have m1 : M≤1 := Mμ.trans (min_le_left _ _)
  have ms : L*cS*M≤1/2 := by
    have E := Mμ.trans (min_le_right (1:ℝ) ((2*(L*cS+1))⁻¹))
    have J : M*(2*(L*cS+1))≤1 :=
      (mul_le_mul_of_nonneg_right E d0.le).trans_eq (inv_mul_cancel₀ d0.ne')
    nlinarith only [J,M0]
  have physical (y : SpaceModel) (hy : y∈ball z 1) :
      d y*H y≤L*(4*cU*M+cS*M*(M+S)) := by
    let r := restAnnularQuarterRadius z y
    have r0 : 0<r := div_pos (dp y hy) (by norm_num)
    have yr2 : ball y (2*r)⊆ball z 1 := by
      intro a ha
      have h' : a∈ball y (d y/2) := by
        have E : 2*r=d y/2 := by unfold r d restAnnularQuarterRadius; ring
        rwa [←E]
      exact (actualGraph_distance_to_ball_boundary_comparable z y a 1 hy h').1
    have yr : ball y r⊆ball z 1 := (ball_subset_ball (by linarith only [r0])).trans yr2
    have pay (i : I) (a b : Ix3) :
        r^2*|graphCoreHessian (u i) y a b|≤N*(r*cU*M+r^2*cS*M*(M+S)) :=
      Schauder y r r0 (u i) (src i) A _ _ (by positivity) (by positivity)
        ((hC i).mono (yr2.trans (ball_subset_ball (by norm_num))))
        (hU y hy i) (hS S S0 Smax y hy i) (hA y hy)
        (fun v hv=>hSym v (yr hv)) (fun v hv=>hPos v (yr hv)) (fun v hv=>hEq i v (yr hv)) a b
    have price : r^2*H y≤L*(r*cU*M+r^2*cS*M*(M+S)) := by
      unfold H restCombinedFieldHessianSize actualGraphFullHessianSize
      simp only [Finset.mul_sum]
      refine (Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun a _=>Finset.sum_le_sum (fun b _=>pay i a b)))).trans_eq ?_
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold L
      push_cast
      ring
    have K : r*H y≤L*(cU*M+r*cS*M*(M+S)) := by
      apply (mul_le_mul_iff_of_pos_left r0).1
      exact (show r*(r*H y)=r^2*H y by ring).le.trans (price.trans_eq (by ring))
    have K' := mul_le_mul_of_nonneg_left K (show (0:ℝ)≤4 by norm_num)
    have Er : 4*r=d y := by unfold r d restAnnularQuarterRadius; ring
    calc
      _=4*(r*H y) := by rw [←Er]; ring
      _≤4*(L*(cU*M+r*cS*M*(M+S))) := K'
      _=L*(4*cU*M+(d y)*cS*M*(M+S)) := by rw [←Er]; ring
      _≤_ := by
        have h := mul_le_mul_of_nonneg_right (d1 y) (show 0≤cS*M*(M+S) by positivity)
        refine mul_le_mul_of_nonneg_left (add_le_add (le_refl _) ?_) L0
        simpa only [one_mul,mul_assoc] using h
  have P : S≤L*(4*cU*M+cS*M*(M+S)) := by
    apply csSup_le hV
    rintro _ ⟨y,hy,rfl⟩
    exact physical y hy
  have m : L*cS*M*M≤L*cS*M := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left m1
      (show 0≤L*cS*M by positivity)
  have p := mul_le_mul_of_nonneg_right ms S0
  have Bnd : S≤2*L*(4*cU+cS)*M := by linarith only [P,m,p]
  have dhalf : 1/2≤d x := by
    have h := mem_ball.mp hx
    unfold d restAnnularBoundaryDistance
    linarith only [h]
  have J := Smax x (ball_subset_ball (by norm_num) hx)
  have Hx : (1/2:ℝ)*H x≤S := (mul_le_mul_of_nonneg_right dhalf (H0 x)).trans J
  change H x≤C*M
  unfold C
  linarith only [Hx,Bnd]

#print axioms rest_combined_field_Hessian_continuousOn
#print axioms rest_actual_annular_Hessian_small_absorption
end
end EMClassification.Tod3.RestHarmonic
