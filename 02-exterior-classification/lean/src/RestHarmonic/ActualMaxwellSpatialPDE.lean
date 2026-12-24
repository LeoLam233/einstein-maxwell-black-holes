import integration_tod3.RestActualMaxwellPotentialEquation
import integration_tod3.RestActualHarmonicSpatialPDE

/-! The same written stationary electric or magnetic potential
has an actual spatial Euclidean Laplacian. The original Komar
term and the small inverse-metric defect both remain explicit. -/
namespace EMClassification.Tod3.RestHarmonic
open Filter Set Tod4 StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem rest_scalar_second_derivatives_commute
    (f : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (h : ContDiffAt ℝ 2 f x)
    (a b : Ix4) :
    restWrittenScalarSecond f x a b=restWrittenScalarSecond f x b a := by
  have H := actual_partial_scalarOne f x h a b
  have J := actual_partial_scalarOne f x h b a
  change HasFDerivAt (fun y=>chartPartial f y b) _ x at H
  change HasFDerivAt (fun y=>chartPartial f y a) _ x at J
  change fderiv ℝ (fun y=>chartPartial f y b) x (eAxis a)=
    fderiv ℝ (fun y=>chartPartial f y a) x (eAxis b)
  rw [H.fderiv,J.fderiv]
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]
    using h.isSymmSndFDerivAt (by norm_num) (eAxis a) (eAxis b)

theorem rest_scalar_stationary_time_Hessian_zero
    (f : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (h : ContDiffAt ℝ 2 f x)
    (hT : (fun y=>chartPartial f y 0)=ᶠ[𝓝 x] (fun _=>0)) (a : Ix4) :
    restWrittenScalarSecond f x a 0=0 ∧ restWrittenScalarSecond f x 0 a=0 := by
  have P : restWrittenScalarSecond f x a 0=0 := by
    change fderiv ℝ (fun y=>chartPartial f y 0) x (eAxis a)=0
    rw [hT.fderiv_eq]
    simp
  exact ⟨P,(rest_scalar_second_derivatives_commute f x h 0 a).trans P⟩

theorem rest_scalar_stationary_principal_is_spatial
    (g : Cov2) (f : SpaceTimeModel→ℝ) (z : SpaceTimeModel) (h : ContDiffAt ℝ 2 f z)
    (hT : (fun y=>chartPartial f y 0)=ᶠ[𝓝 z] (fun _=>0)) :
    restHarmonicContract (restWrittenMetricInv g z) (restWrittenScalarSecond f z)=
       ∑ a : Ix3,∑ k : Ix3,restWrittenMetricInv g z a.succ k.succ*
         restWrittenScalarSecond f z a.succ k.succ := by
  let p (a k : Ix4) := restWrittenMetricInv g z a k*restWrittenScalarSecond f z a k
  have P (a : Ix4) : p a 0=0 := by
    unfold p
    rw [(rest_scalar_stationary_time_Hessian_zero f z h hT a).1,mul_zero]
  have Q (k : Ix4) : p 0 k=0 := by
    unfold p
    rw [(rest_scalar_stationary_time_Hessian_zero f z h hT k).2,mul_zero]
  have H (a : Ix4) : (∑ k : Ix4,p a k)=(∑ k : Ix3,p a k.succ) := by
    rw [Fin.sum_univ_succ,P,zero_add]
  change (∑ a : Ix4,∑ k : Ix4,p a k)=(∑ a : Ix3,∑ k : Ix3,p a.succ k.succ)
  simp_rw [H]
  rw [Fin.sum_univ_succ]
  simp only [Q,Finset.sum_const_zero,zero_add]

def restScalarEuclideanDefect (g : Cov2) (f : SpaceTimeModel→ℝ) (z : SpaceTimeModel) : ℝ :=
  ∑ a : Ix3,∑ k : Ix3,((if a=k then 1 else 0)-restWrittenMetricInv g z a.succ k.succ)*
    restWrittenScalarSecond f z a.succ k.succ

theorem rest_written_scalar_trace_plus_defect (g : Cov2) (f : SpaceTimeModel→ℝ) (z : SpaceTimeModel) :
    (∑ a : Ix3,restWrittenScalarSecond f z a.succ a.succ)=
      (∑ a : Ix3,∑ k : Ix3,restWrittenMetricInv g z a.succ k.succ*
        restWrittenScalarSecond f z a.succ k.succ)+restScalarEuclideanDefect g f z := by
  have H : (∑ a : Ix3,restWrittenScalarSecond f z a.succ a.succ)=
      ∑ a : Ix3,∑ k : Ix3,(if a=k then (1:ℝ) else 0)*restWrittenScalarSecond f z a.succ k.succ := by
    refine Finset.sum_congr rfl (fun a _=>?_ )
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ h
      simp [Ne.symm h]
    · simp
  unfold restScalarEuclideanDefect
  simp only [sub_mul,Finset.sum_sub_distrib]
  rw [H]
  ring

theorem rest_actual_Maxwell_same_spatial_Laplacian
    (g B : Cov2) (φ : SpaceTimeModel→ℝ) (W : SpaceModel→ℝ) (c s : ℝ) (x : SpaceModel)
    (U : Set SpaceModel) (V : Set SpaceTimeModel) (hU : IsOpen U) (hV : IsOpen V)
    (hx : x∈U) (hm : MapsTo (restTimeWrittenSlice s) U V)
    (hRead : ∀ y∈U,W y=φ (restTimeWrittenSlice s y)-c)
    (hφ : ∀ y∈V,ContDiffAt ℝ 2 φ y)
    (hTφ : ∀ y∈V,chartPartial φ y 0=0)
    (hΦ : ∀ y∈V,∀ b,chartPartial φ y b=B y 0 b)
    (hSk : ∀ y∈V,∀ a b,B y a b= -B y b a)
    (hdiv : ∀ d,restLowerMaxwellTrace (g (restTimeWrittenSlice s x))⁻¹
      (chartLowerTwoNabla g B (restTimeWrittenSlice s x)) d=0)
    (hH : ∀ d,restWrittenHarmonicLower g (restTimeWrittenSlice s x) d=0)
    (hg : ∀ y,(g y).transpose=g y)
    (hTg : ∀ i j,restWrittenMetricFirst g (restTimeWrittenSlice s x) 0 i j=0) :
    let z := restTimeWrittenSlice s x
    graphCoreLaplacian W x= -(1/2:ℝ)*(∑ b : Ix4,∑ k : Ix4,
      raiseTwo g (restWrittenTimeExterior g) z b k*B z b k)+restScalarEuclideanDefect g φ z := by
  let z := restTimeWrittenSlice s x
  have Z : z∈V := hm hx
  have Ne : ∀ᶠ y in 𝓝 z,y∈V := hV.mem_nhds Z
  have H := rest_actual_Maxwell_potential_harmonic_principal g B φ z
    (Ne.mono hΦ) (Ne.mono hSk) hdiv hH
  rw [rest_scalar_stationary_principal_is_spatial g φ z (hφ z Z) (Ne.mono hTφ),
    rest_actual_Maxwell_source_original_Komar g B z hg hTg (hSk z Z)] at H
  unfold graphCoreLaplacian
  simp_rw [rest_actual_same_scalar_cartesian_Hessian φ W c s x U V hU hV hx hm hRead hφ]
  change (∑ a : Ix3,restWrittenScalarSecond φ z a.succ a.succ)=_
  rw [rest_written_scalar_trace_plus_defect,H]

#print axioms rest_scalar_second_derivatives_commute
#print axioms rest_scalar_stationary_principal_is_spatial
#print axioms rest_actual_Maxwell_same_spatial_Laplacian
end
end EMClassification.Tod3.RestHarmonic
