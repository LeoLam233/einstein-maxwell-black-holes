import TOD4_SCHAUDER_ACTUAL_PHYSICAL_UNIFORM_HESSIAN_R8

/-! A local magnifier in the actual Cartesian chart. The
normalized Hessian is exactly ρ² times the same native Hessian,
so the existing physical Schauder estimate applies with no
new selected chart derivative. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 SpinClifford
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def restScaledAnnularMap (z : SpaceModel) (ρ : ℝ) (y : SpaceModel) : SpaceModel :=
  z+ρ • y

def restScaledAnnularCentered (u : SpaceModel→ℝ) (z : SpaceModel) (ρ : ℝ) (y : SpaceModel) : ℝ :=
  u (restScaledAnnularMap z ρ y)-u z

theorem rest_actual_scaled_annular_map_hasFDerivAt (z y : SpaceModel) (ρ : ℝ) :
    HasFDerivAt (restScaledAnnularMap z ρ) (ρ • ContinuousLinearMap.id ℝ SpaceModel) y := by
  let L : SpaceModel→L[ℝ]SpaceModel := ρ • ContinuousLinearMap.id ℝ SpaceModel
  exact L.hasFDerivAt.const_add z

theorem rest_actual_scaled_annular_map_contDiff (z : SpaceModel) (ρ : ℝ) :
    ContDiff ℝ ∞ (restScaledAnnularMap z ρ) := by
  let L : SpaceModel→L[ℝ]SpaceModel := ρ • ContinuousLinearMap.id ℝ SpaceModel
  exact contDiff_const.add L.contDiff

theorem rest_scaled_annular_maps_ball (z : SpaceModel) (ρ r : ℝ) (ρ0 : 0<ρ) :
    MapsTo (restScaledAnnularMap z ρ) (ball 0 r) (ball z (ρ*r)) := by
  intro y h
  have hy : ‖y‖<r := by simpa only [mem_ball,dist_zero_right] using h
  rw [mem_ball,dist_eq_norm,restScaledAnnularMap,add_comm z,add_sub_cancel_right,norm_smul,
    Real.norm_of_nonneg ρ0.le]
  exact mul_lt_mul_of_pos_left hy ρ0

theorem rest_actual_scaled_annular_direction
    (u : SpaceModel→ℝ) (z x e : SpaceModel) (ρ : ℝ)
    (h : DifferentiableAt ℝ u (restScaledAnnularMap z ρ x)) :
    graphDir e (restScaledAnnularCentered u z ρ) x=
      ρ*graphDir e u (restScaledAnnularMap z ρ x) := by
  have X := h.hasFDerivAt.comp x (rest_actual_scaled_annular_map_hasFDerivAt z x ρ)
  change HasFDerivAt (fun y=>u (restScaledAnnularMap z ρ y)) _ x at X
  have L := (X.sub (hasFDerivAt_const (u z) x)).fderiv
  change fderiv ℝ (restScaledAnnularCentered u z ρ) x=_ at L
  unfold graphDir
  rw [L,sub_zero,ContinuousLinearMap.comp_apply]
  simp only [smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]

theorem rest_actual_scaled_annular_Hessian
    (u : SpaceModel→ℝ) (z x : SpaceModel) (ρ : ℝ)
    (h : ContDiffAt ℝ 2 u (restScaledAnnularMap z ρ x))
    (hN : ∀ᶠ y in 𝓝 (restScaledAnnularMap z ρ x),DifferentiableAt ℝ u y) (i j : Ix3) :
    graphCoreHessian (restScaledAnnularCentered u z ρ) x i j=
      ρ^2*graphCoreHessian u (restScaledAnnularMap z ρ x) i j := by
  let F := restScaledAnnularMap z ρ
  let g := graphDir (endUnitAxis j) u
  have hx : ContinuousAt F x := (rest_actual_scaled_annular_map_contDiff z ρ).continuous.continuousAt
  have ev : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ u (F y) := hx hN
  have eq : graphDir (endUnitAxis j) (restScaledAnnularCentered u z ρ)=ᶠ[𝓝 x]
      (fun y=>ρ*g (F y)) := ev.mono (fun y hy=>rest_actual_scaled_annular_direction u z y _ ρ hy)
  have H : DifferentiableAt ℝ g (F x) := by
    have V := (h.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
    exact ((ContinuousLinearMap.apply ℝ ℝ (endUnitAxis j)).differentiableAt.comp (F x) V)
  have R := H.hasFDerivAt.comp x (rest_actual_scaled_annular_map_hasFDerivAt z x ρ)
  change HasFDerivAt (fun y=>g (F y)) _ x at R
  have T := (R.const_mul ρ).fderiv
  change fderiv ℝ (graphDir (endUnitAxis j) (restScaledAnnularCentered u z ρ)) x (endUnitAxis i)=
    ρ^2*fderiv ℝ g (F x) (endUnitAxis i)
  rw [eq.fderiv_eq,T]
  simp only [smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul]
  ring

theorem rest_actual_scaled_annular_center_Schauder
    (α ℓ B : ℝ) (α0 : 0<α) (α1 : α<1) (ℓ0 : 0<ℓ) (B0 : 0≤B) :
    ∃ C≥0,∀ (z : SpaceModel) (ρ : ℝ),0<ρ→
      ∀ (u f : SpaceModel→ℝ) (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (U S : ℝ),0≤U→0≤S→
      ContDiffOn ℝ 2 u (ball z (2*ρ)) →
      (∀ y∈ball (0:SpaceModel) 1,|restScaledAnnularCentered u z ρ y|≤U) →
      ActualGraphLocalScalarHolderBound (ball 0 1) α S (fun y=>ρ^2*f (restScaledAnnularMap z ρ y)) →
      (∀ i j,ActualGraphLocalScalarHolderBound (ball 0 1) α B
        (fun y=>A (restScaledAnnularMap z ρ y) i j)) →
      (∀ y∈ball z ρ,∀ i j,A y i j=A y j i) →
      (∀ y∈ball z ρ,∀ v : SpaceModel,ℓ*‖v‖^2≤spinPhysicalQuadratic (A y) (fun i=>v i)) →
      (∀ y∈ball z ρ,actualNewtonMatrixContraction A (graphCoreHessian u) y=f y) →
      ∀ i j,ρ^2*|graphCoreHessian u z i j|≤C*(U+S) := by
  obtain ⟨C,C0,Schauder⟩ := actualGraph_true_interior_uniform_Hessian α ℓ B α0 α1 ℓ0 B0
  refine ⟨C,C0,?_ ⟩
  intro z ρ ρ0 u f A U S U0 S0 hu uh hF hA hSym hPos hEq i j
  let R := restScaledAnnularMap z ρ
  let v := restScaledAnnularCentered u z ρ
  let F := fun y=>ρ^2*f (R y)
  let Q := A ∘ R
  have in1 : MapsTo R (ball 0 1) (ball z ρ) := by
    simpa only [mul_one] using rest_scaled_annular_maps_ball z ρ 1 ρ0
  have in2 : MapsTo R (ball 0 2) (ball z (2*ρ)) := by
    simpa only [mul_comm ρ] using rest_scaled_annular_maps_ball z ρ 2 ρ0
  have hv : ContDiffOn ℝ 2 v (ball 0 2) :=
    (hu.comp ((rest_actual_scaled_annular_map_contDiff z ρ).of_le (by simp)).contDiffOn in2).sub contDiffOn_const
  have H (y : SpaceModel) (hy : y∈ball (0:SpaceModel) 1) (a b : Ix3) :
      graphCoreHessian v y a b=ρ^2*graphCoreHessian u (R y) a b := by
    have rY : R y∈ball z (2*ρ) := in2 (ball_subset_ball (by norm_num) hy)
    have hA : ContDiffAt ℝ 2 u (R y) := (hu (R y) rY).contDiffAt (isOpen_ball.mem_nhds rY)
    have hf : ∀ᶠ q in 𝓝 (R y),DifferentiableAt ℝ u q := by
      filter_upwards [isOpen_ball.mem_nhds rY] with q hq
      exact ((hu q hq).contDiffAt (isOpen_ball.mem_nhds hq)).differentiableAt (by norm_num)
    exact rest_actual_scaled_annular_Hessian u z y ρ hA hf a b
  have eq (y : SpaceModel) (hy : y∈ball (0:SpaceModel) 1) :
      actualNewtonMatrixContraction Q (graphCoreHessian v) y=F y := by
    have t := hEq (R y) (in1 hy)
    unfold actualNewtonMatrixContraction F
    unfold actualNewtonMatrixContraction at t
    simp_rw [H y hy]
    rw [←t]
    simp only [Finset.mul_sum,Q,Function.comp_apply]
    exact Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>by ring))
  have J := Schauder 0 1 zero_lt_one le_rfl v F Q U S U0 S0
    (by simpa only [one_mul,mul_one] using hv) uh hF hA
    (fun y hy=>hSym (R y) (in1 hy)) (fun y hy=>hPos (R y) (in1 hy)) eq
    0 (mem_ball_self (by norm_num)) i j
  rw [H 0 (mem_ball_self zero_lt_one),abs_mul,abs_of_nonneg (sq_nonneg _)] at J
  have id : R 0=z := by simp [R,restScaledAnnularMap]
  rw [id] at J
  simpa only [one_pow,one_mul] using J

#print axioms rest_actual_scaled_annular_direction
#print axioms rest_actual_scaled_annular_Hessian
#print axioms rest_actual_scaled_annular_center_Schauder
end
end EMClassification.Tod3.RestHarmonic
