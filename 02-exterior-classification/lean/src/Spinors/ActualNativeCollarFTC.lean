import integration_tod3.SpinActualCubeUniformSobolev
import integration_tod3.SpinActualSpaceCubeVolume
import integration_tod3.SpinActualWeakSmooth

/-! Rectangular Stokes on an actual physical collar chart. The
first two axes have no lateral flux after the chart's compact
partition cutoffs; the third axis has its two true face readings. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter MeasureTheory Function SpinCompactness SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

abbrev actualSpinRectMeasure (l u : ℝ) : Measure ℝ := volume.restrict (Ioc l u)

theorem actual_cube_box_integrable_continuous
    (q : CubePoint→ℝ) (C : Continuous q) (l u k v a b : ℝ) :
    Integrable q (((actualSpinRectMeasure l u).prod (actualSpinRectMeasure k v)).prod
      (actualSpinRectMeasure a b)) := by
  let K := (Icc l u ×ˢ Icc k v) ×ˢ Icc a b
  let D := (Ioc l u ×ˢ Ioc k v) ×ˢ Ioc a b
  have CK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have DK : D⊆K := Set.prod_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) Ioc_subset_Icc_self
  have I : IntegrableOn q D cubeLebesgue :=
    (C.continuousOn.integrableOn_compact CK).mono_set DK
  unfold actualSpinRectMeasure
  rw [Measure.prod_restrict,Measure.prod_restrict]
  exact I

theorem actual_cube_face_integrable_continuous
    (q : ℝ×ℝ→ℝ) (C : Continuous q) (l u k v : ℝ) :
    Integrable q ((actualSpinRectMeasure l u).prod (actualSpinRectMeasure k v)) := by
  let K := Icc l u ×ˢ Icc k v
  let D := Ioc l u ×ˢ Ioc k v
  have CK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have DK : D⊆K := Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have I : IntegrableOn q D ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (C.continuousOn.integrableOn_compact CK).mono_set DK
  unfold actualSpinRectMeasure
  rw [Measure.prod_restrict]
  exact I

theorem actual_spin_collar_box_FTC
    (W : Fin 3→CubePoint→ℝ) (C : ∀ i,ContDiff ℝ ∞ (W i))
    (l u k v a b : ℝ) (lu : l≤u) (kv : k≤v) (ab : a≤b)
    (f₁ : ∀ y z,W 0 ((u,y),z)=W 0 ((l,y),z))
    (f₂ : ∀ x z,W 1 ((x,v),z)=W 1 ((x,k),z)) :
    let μ := (actualSpinRectMeasure l u).prod (actualSpinRectMeasure k v)
    let ν := actualSpinRectMeasure a b
    (∫ p,∑ i,chartDirectional (cubeCoordinate i) (W i) p ∂μ.prod ν)=
      (∫ q,W 2 (q,b) ∂μ)-(∫ q,W 2 (q,a) ∂μ) := by
  dsimp only
  let μ₁ := actualSpinRectMeasure l u
  let μ₂ := actualSpinRectMeasure k v
  let ν := actualSpinRectMeasure a b
  let μ := μ₁.prod μ₂
  let d := fun i=>chartDirectional (cubeCoordinate i) (W i)
  have D (i : Fin 3) : Continuous (d i) := (smooth_chartDirectional (C i) _).continuous
  have J (i : Fin 3) : Integrable (d i) (μ.prod ν) :=
    actual_cube_box_integrable_continuous (d i) (D i) l u k v a b
  have wx (y z : ℝ) : (∫ t,d 0 ((t,y),z) ∂μ₁)=0 := by
    have H (x : ℝ) : HasDerivAt (fun t=>W 0 ((t,y),z)) (d 0 ((x,y),z)) x := by
      simpa [d,cubeCoordinate,cubeDirectionX,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] using
        actual_cube_lineDeriv (W 0) ((C 0).differentiable (by simp)) ((0,y),z) cubeDirectionX x
    have N : Continuous (fun t=>d 0 ((t,y),z)) :=
      (D 0).comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
    have E := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=l) (b:=u) (fun x _=>H x) (N.intervalIntegrable l u)
    rw [intervalIntegral.integral_of_le lu,f₁,sub_self] at E
    exact E
  have wy (x z : ℝ) : (∫ t,d 1 ((x,t),z) ∂μ₂)=0 := by
    have H (y : ℝ) : HasDerivAt (fun t=>W 1 ((x,t),z)) (d 1 ((x,y),z)) y := by
      simpa [d,cubeCoordinate,cubeDirectionY,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] using
        actual_cube_lineDeriv (W 1) ((C 1).differentiable (by simp)) ((x,0),z) cubeDirectionY y
    have N : Continuous (fun t=>d 1 ((x,t),z)) :=
      (D 1).comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
    have E := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=k) (b:=v) (fun y _=>H y) (N.intervalIntegrable k v)
    rw [intervalIntegral.integral_of_le kv,f₂,sub_self] at E
    exact E
  have wz (q : ℝ×ℝ) : (∫ t,d 2 (q,t) ∂ν)=W 2 (q,b)-W 2 (q,a) := by
    rcases q with ⟨q₁,q₂⟩
    let q : ℝ×ℝ := (q₁,q₂)
    have H (z : ℝ) : HasDerivAt (fun t=>W 2 (q,t)) (d 2 (q,z)) z := by
      simpa [q,d,cubeCoordinate,cubeDirectionZ,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] using
        actual_cube_lineDeriv (W 2) ((C 2).differentiable (by simp)) (q,0) cubeDirectionZ z
    have N : Continuous (fun t=>d 2 (q,t)) := (D 2).comp (continuous_const.prodMk continuous_id)
    have E := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=a) (b:=b) (fun z _=>H z) (N.intervalIntegrable a b)
    rwa [intervalIntegral.integral_of_le ab] at E
  have zero₁ : (∫ p,d 0 p ∂μ.prod ν)=0 := by
    rw [integral_prod_symm _ (J 0)]
    have E (z : ℝ) : (∫ q : ℝ×ℝ,d 0 (q,z) ∂μ)=0 := by
      have I := actual_cube_face_integrable_continuous (fun q=>d 0 (q,z))
        ((D 0).comp (continuous_id.prodMk continuous_const)) l u k v
      rw [integral_prod_symm _ I]
      change (∫ y,∫ t,d 0 ((t,y),z) ∂μ₁ ∂μ₂)=_
      simp_rw [wx]
      exact integral_zero _ _
    simp_rw [E]
    exact integral_zero _ _
  have zero₂ : (∫ p,d 1 p ∂μ.prod ν)=0 := by
    rw [integral_prod_symm _ (J 1)]
    have E (z : ℝ) : (∫ q : ℝ×ℝ,d 1 (q,z) ∂μ)=0 := by
      have I := actual_cube_face_integrable_continuous (fun q=>d 1 (q,z))
        ((D 1).comp (continuous_id.prodMk continuous_const)) l u k v
      rw [integral_prod _ I]
      change (∫ x,∫ t,d 1 ((x,t),z) ∂μ₂ ∂μ₁)=_
      simp_rw [wy]
      exact integral_zero _ _
    simp_rw [E]
    exact integral_zero _ _
  have boundary : (∫ p,d 2 p ∂μ.prod ν)=(∫ q,W 2 (q,b) ∂μ)-(∫ q,W 2 (q,a) ∂μ) := by
    rw [integral_prod _ (J 2)]
    simp_rw [wz]
    exact integral_sub (actual_cube_face_integrable_continuous (fun q=>W 2 (q,b))
      ((C 2).continuous.comp (continuous_id.prodMk continuous_const)) l u k v)
      (actual_cube_face_integrable_continuous (fun q=>W 2 (q,a))
      ((C 2).continuous.comp (continuous_id.prodMk continuous_const)) l u k v)
  change (∫ p,∑ i,d i p ∂μ.prod ν)=_
  rw [integral_finsetSum _ (fun i _=>J i)]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,zero₁,zero_add,add_zero]
  change (∫ p,d 1 p ∂μ.prod ν)+(∫ p,d 2 p ∂μ.prod ν)=_
  rw [zero₂,zero_add,boundary]

#print axioms actual_cube_box_integrable_continuous
#print axioms actual_spin_collar_box_FTC
end
end EMClassification.Tod3.SpinClifford
