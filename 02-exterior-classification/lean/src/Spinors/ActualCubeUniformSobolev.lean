import integration_tod3.SpinActualCubeTripleFTC
import integration_tod3.SpinActualWeakDerivative

/-! Close the boundary-free uniform estimate for a genuinely smooth
compactly supported chart function. The three lower faces are chosen
outside the same true support, and the two differentiated supports
are contained in it. -/
namespace EMClassification.Tod3.SpinWeak
open Set Function MeasureTheory SpinCompactness
open scoped ContDiff
noncomputable section

def cubeDirectionX : CubePoint := ((1,0),0)
def cubeDirectionY : CubePoint := ((0,1),0)
def cubeDirectionZ : CubePoint := ((0,0),1)

theorem smooth_chartDirectional {f : CubePoint→ℝ} (F : ContDiff ℝ ∞ f) (v : CubePoint) :
    ContDiff ℝ ∞ (chartDirectional v f) :=
  (F.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem actual_cube_lineDeriv (f : CubePoint→ℝ) (df : Differentiable ℝ f) (p v : CubePoint) (t : ℝ) :
    HasDerivAt (fun r=>f (p+r • v)) (chartDirectional v f (p+t • v)) t := by
  have L := (hasDerivAt_const t p).add ((hasDerivAt_id t).smul_const v)
  rw [zero_add,one_smul] at L
  exact (df (p+t • v)).hasFDerivAt.comp_hasDerivAt t L

theorem chart_compact_mixed_deriv_L1_sup (f : CubePoint→ℝ)
    (cf : ContDiff ℝ ∞ f) (hf : HasCompactSupport f) (p : CubePoint) :
    |f p|≤∫ x,|chartDirectional cubeDirectionZ
      (chartDirectional cubeDirectionY (chartDirectional cubeDirectionX f)) x| ∂cubeLebesgue := by
  let f₁ := chartDirectional cubeDirectionX f
  let f₂ := chartDirectional cubeDirectionY f₁
  let f₃ := chartDirectional cubeDirectionZ f₂
  have cf₁ : ContDiff ℝ ∞ f₁ := smooth_chartDirectional cf _
  have cf₂ : ContDiff ℝ ∞ f₂ := smooth_chartDirectional cf₁ _
  have cf₃ : ContDiff ℝ ∞ f₃ := smooth_chartDirectional cf₂ _
  have fs₁ : tsupport f₁⊆tsupport f := tsupport_fderiv_apply_subset ℝ cubeDirectionX
  have fs₂ : tsupport f₂⊆tsupport f₁ := tsupport_fderiv_apply_subset ℝ cubeDirectionY
  have hs₃ : HasCompactSupport f₃ := ((hf.fderiv_apply ℝ cubeDirectionX).fderiv_apply ℝ
    cubeDirectionY).fderiv_apply ℝ cubeDirectionZ
  have i₃ : Integrable f₃ cubeLebesgue := cf₃.continuous.integrable_of_hasCompactSupport hs₃
  rcases p with ⟨⟨x,y⟩,z⟩
  obtain ⟨R,bhd⟩ := hf.isCompact.isBounded.subset_closedBall (0 : CubePoint)
  let a := min x (-|R|-1)
  let b := min y (-|R|-1)
  let c := min z (-|R|-1)
  have A : a≤x := min_le_left _ _
  have B : b≤y := min_le_left _ _
  have C : c≤z := min_le_left _ _
  have bounds {u : ℝ} (H : u≤ -|R|-1) : R < |u| := by
    have K := le_abs_self R
    have hp := abs_nonneg R
    have hu : u<0 := by linarith
    rw [abs_of_neg hu]
    linarith
  have above₁ : R < |a| := bounds (min_le_right _ _)
  have above₂ : R < |b| := bounds (min_le_right _ _)
  have above₃ : R < |c| := bounds (min_le_right _ _)
  have normBound {q : CubePoint} (hq : q∈tsupport f) : ‖q‖≤R := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using bhd hq
  have outA (t r : ℝ) : ((a,t),r) ∉ tsupport f := by
    intro H
    have N := normBound H
    simp only [Prod.norm_def,Real.norm_eq_abs] at N
    exact (not_lt_of_ge ((le_max_left _ _).trans ((le_max_left _ _).trans N))) above₁
  have outB (t r : ℝ) : ((t,b),r) ∉ tsupport f := by
    intro H
    have N := normBound H
    simp only [Prod.norm_def,Real.norm_eq_abs] at N
    exact (not_lt_of_ge ((le_max_right _ _).trans ((le_max_left _ _).trans N))) above₂
  have outC (t r : ℝ) : ((t,r),c) ∉ tsupport f := by
    intro H
    have N := normBound H
    rw [Prod.norm_def] at N
    exact (not_lt_of_ge ((le_max_right _ _).trans N)) (by simpa only [Real.norm_eq_abs] using above₃)
  have p₀ : f ((a,y),z)=0 := image_eq_zero_of_notMem_tsupport (outA y z)
  have p₁ (t : ℝ) : f₁ ((t,b),z)=0 := image_eq_zero_of_notMem_tsupport
    (fun H=>outB t z (fs₁ H))
  have p₂ (t r : ℝ) : f₂ ((t,r),c)=0 := image_eq_zero_of_notMem_tsupport
    (fun H=>outC t r (fs₁ (fs₂ H)))
  have d₁ (t r s : ℝ) : HasDerivAt (fun v=>f ((v,r),s)) (f₁ ((t,r),s)) t := by
    simpa [f₁,cubeDirectionX,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] using
      actual_cube_lineDeriv f (cf.differentiable (by simp)) ((0,r),s) cubeDirectionX t
  have d₂ (t r s : ℝ) : HasDerivAt (fun v=>f₁ ((t,v),s)) (f₂ ((t,r),s)) r := by
    simpa [f₂,cubeDirectionY,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] using
      actual_cube_lineDeriv f₁ (cf₁.differentiable (by simp)) ((t,0),s) cubeDirectionY r
  have d₃ (t r s : ℝ) : HasDerivAt (fun v=>f₂ ((t,r),v)) (f₃ ((t,r),s)) s := by
    simpa [f₃,cubeDirectionZ,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] using
      actual_cube_lineDeriv f₂ (cf₂.differentiable (by simp)) ((t,r),0) cubeDirectionZ s
  exact actual_cube_tripleFTC f f₁ f₂ f₃ x y z a b c A B C p₀ p₁ p₂
    cf₁.continuous cf₂.continuous cf₃.continuous d₁ d₂ d₃ i₃

#print axioms actual_cube_lineDeriv
#print axioms chart_compact_mixed_deriv_L1_sup
end
end EMClassification.Tod3.SpinWeak

