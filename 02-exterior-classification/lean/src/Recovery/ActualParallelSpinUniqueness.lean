import integration_tod3.RecoveryActualSpinBaseAlignment

/-! Actual unique continuation for the true first-order parallel
section, not a PDE assumption. Normalized local parallel solutions
that agree at a base point cannot change their squared discrepancy. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_native_spin_cov_difference
    (h : SpatialCov2) (z w : SpaceModel→Spin) (x : SpaceModel) (i : Ix3)
    (D : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x)
    (E : ∀ a,DifferentiableAt ℝ (fun y=>w y a) x) :
    actualNativeSpinCov h i (fun y=>z y-w y) x=
      actualNativeSpinCov h i z x-actualNativeSpinCov h i w x := by
  have F : actualNativeSpinPartial i (fun y=>z y-w y) x=
      actualNativeSpinPartial i z x-actualNativeSpinPartial i w x := by
    funext j
    have R := fderiv_fun_sub (D j) (E j)
    change fderiv ℝ (fun y=>z y j-w y j) x _=
      fderiv ℝ (fun y=>z y j) x _-fderiv ℝ (fun y=>w y j) x _
    rw [R,sub_apply]
  have C (a : Tangent) (u v : Spin) :
      writtenSpinConnection a (u-v)=writtenSpinConnection a u-writtenSpinConnection a v := by
    funext j
    fin_cases j <;> apply Complex.ext <;> simp only [writtenSpinConnection] <;> spin_components
  unfold actualNativeSpinCov
  rw [F,C]
  abel

theorem actual_native_spin_parallel_difference_norm_locally_constant
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (z w : SpaceModel→Spin)
    (Z : ∀ i,DifferentiableOn ℝ (fun y=>z y i) Ω)
    (W : ∀ i,DifferentiableOn ℝ (fun y=>w y i) Ω)
    (P : ∀ y∈Ω,∀ i,actualNativeSpinCov h i z y=0)
    (Q : ∀ y∈Ω,∀ i,actualNativeSpinCov h i w y=0)
    (x : SpaceModel) (hx : x∈Ω) :
    (fun y=>sqSpin (z y-w y))=ᶠ[𝓝 x] (fun _=>sqSpin (z x-w x)) := by
  let f := fun y=>sqSpin (z y-w y)
  have DD (y : SpaceModel) (hy : y∈Ω) : HasFDerivAt f (0:SpaceModel→L[ℝ]ℝ) y := by
    let n := O.mem_nhds hy
    have dz (i : Fin 2) := (Z i y hy).differentiableAt n
    have dw (i : Fin 2) := (W i y hy).differentiableAt n
    refine actual_native_parallel_spin_square_gradient h (fun r=>z r-w r) y
      (fun i=>(dz i).sub (dw i)) (fun i=>?_ )
    rw [actual_native_spin_cov_difference h z w y i dz dw,P y hy i,Q y hy i,sub_self]
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp O x hx
  have G (y : SpaceModel) (hy : y∈Metric.ball x r) :
      ‖fderiv ℝ f y-(0:SpaceModel→L[ℝ]ℝ)‖≤0 := by rw [(DD y (sub hy)).fderiv,sub_zero,norm_zero]
  have E (y : SpaceModel) (hy : y∈Metric.ball x r) : f y=f x := by
    have T := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le'
      (fun y hy=>(DD y (sub hy)).differentiableAt) G (Metric.mem_ball_self hr) hy
    have H : ‖f y-f x‖≤0 := by simpa only [sub_zero,zero_apply,zero_mul] using T
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))
  have D' : ∀ᶠ y in 𝓝 x,y∈Metric.ball x r := Metric.ball_mem_nhds x hr
  exact D'.mono E

theorem actual_native_spin_squared_norm_zero_iff (z : Spin) : sqSpin z=0 ↔ z=0 := by
  constructor
  · intro h
    unfold sqSpin hRe at h
    have R (i : Fin 2) : (z i).re=0 := by
      fin_cases i
      · change (z 0).re=0
        have A : (z 0).re*(z 0).re=0 := by nlinarith only [h,sq_nonneg ((z 0).re),sq_nonneg ((z 0).im),sq_nonneg ((z 1).re),sq_nonneg ((z 1).im)]
        exact mul_self_eq_zero.mp A
      · change (z 1).re=0
        have A : (z 1).re*(z 1).re=0 := by nlinarith only [h,sq_nonneg ((z 0).re),sq_nonneg ((z 0).im),sq_nonneg ((z 1).re),sq_nonneg ((z 1).im)]
        exact mul_self_eq_zero.mp A
    have I (i : Fin 2) : (z i).im=0 := by
      fin_cases i
      · change (z 0).im=0
        have A : (z 0).im*(z 0).im=0 := by nlinarith only [h,sq_nonneg ((z 0).re),sq_nonneg ((z 0).im),sq_nonneg ((z 1).re),sq_nonneg ((z 1).im)]
        exact mul_self_eq_zero.mp A
      · change (z 1).im=0
        have A : (z 1).im*(z 1).im=0 := by nlinarith only [h,sq_nonneg ((z 0).re),sq_nonneg ((z 0).im),sq_nonneg ((z 1).re),sq_nonneg ((z 1).im)]
        exact mul_self_eq_zero.mp A
    funext i
    exact Complex.ext (R i) (I i)
  · rintro rfl
    simp [sqSpin,hRe]

theorem actual_native_parallel_spin_discrepancy_zero_germ
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (z w : SpaceModel→Spin)
    (Z : ∀ i,DifferentiableOn ℝ (fun y=>z y i) Ω)
    (W : ∀ i,DifferentiableOn ℝ (fun y=>w y i) Ω)
    (P : ∀ y∈Ω,∀ i,actualNativeSpinCov h i z y=0)
    (Q : ∀ y∈Ω,∀ i,actualNativeSpinCov h i w y=0)
    (x : SpaceModel) (hx : x∈Ω) (same : z x=w x) :
    z=ᶠ[𝓝 x] w := by
  have A := actual_native_spin_parallel_difference_norm_locally_constant Ω O h z w Z W P Q x hx
  filter_upwards [A] with y hy
  apply sub_eq_zero.mp
  apply (actual_native_spin_squared_norm_zero_iff _).mp
  change sqSpin (z y-w y)=sqSpin (z x-w x) at hy
  rw [hy,same,sub_self]
  exact (actual_native_spin_squared_norm_zero_iff _).mpr rfl

#print axioms actual_native_spin_cov_difference
#print axioms actual_native_spin_parallel_difference_norm_locally_constant
#print axioms actual_native_spin_squared_norm_zero_iff
#print axioms actual_native_parallel_spin_discrepancy_zero_germ
end
end EMClassification.Tod3.SpinClifford
