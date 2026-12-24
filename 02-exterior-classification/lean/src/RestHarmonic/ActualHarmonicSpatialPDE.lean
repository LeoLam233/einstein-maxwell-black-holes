import integration_tod3.RestActualTrueHarmonicSlice
import integration_tod3.RestActualHarmonicDensityBridge

/-! Stationary harmonic vacuum reduction in the same affine
Cartesian slice. Time Hessian entries truly vanish; the gap from
the spatial Lorentz inverse to the Euclidean Laplacian is kept
explicit as a small coefficient times the same second jet. -/
namespace EMClassification.Tod3.RestHarmonic
open Filter Set Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem rest_true_time_slice_continuous (s : ℝ) : Continuous (restTimeWrittenSlice s) :=
  continuous_const.add restSpatialToSpaceTime.continuous

theorem rest_actual_same_scalar_cartesian_Hessian
    (f : SpaceTimeModel→ℝ) (W : SpaceModel→ℝ) (c s : ℝ) (x : SpaceModel)
    (U : Set SpaceModel) (V : Set SpaceTimeModel) (hU : IsOpen U) (_hV : IsOpen V)
    (hx : x∈U) (hm : MapsTo (restTimeWrittenSlice s) U V)
    (hRead : ∀ y∈U,W y=f (restTimeWrittenSlice s y)-c)
    (hf : ∀ y∈V,ContDiffAt ℝ 2 f y) (a k : Ix3) :
    graphCoreHessian W x a k=
      chartPartial (fun z=>chartPartial f z k.succ) (restTimeWrittenSlice s x) a.succ := by
  let G := fun z=>chartPartial f z k.succ
  have E : graphDir (endUnitAxis k) W=ᶠ[𝓝 x] (fun y=>G (restTimeWrittenSlice s y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    refine rest_actual_cut_field_same_spatial_derivative f W c s y
      ((hf _ (hm hy)).differentiableAt (by norm_num)) ?_ k
    filter_upwards [hU.mem_nhds hy] with z hz
    exact hRead z hz
  have HD : DifferentiableAt ℝ G (restTimeWrittenSlice s x) :=
    (StationaryRicci.actual_partial_scalarOne f (restTimeWrittenSlice s x) (hf _ (hm hx)) k.succ k.succ).differentiableAt
  have X := rest_actual_on_same_slice_spatial_derivative G s x HD a
  change fderiv ℝ (graphDir (endUnitAxis k) W) x (endUnitAxis a)=_
  rw [E.fderiv_eq]
  exact X

theorem rest_written_stationary_time_Hessian_zero
    (g : Cov2) (z : SpaceTimeModel)
    (hg : ∀ i j,ContDiffAt ℝ 2 (fun y=>g y i j) z)
    (hT : ∀ᶠ y in 𝓝 z,∀ i j,restWrittenMetricFirst g y 0 i j=0)
    (a i j : Ix4) :
    restWrittenMetricSecond g z a 0 i j=0 ∧ restWrittenMetricSecond g z 0 a i j=0 := by
  have E : (fun y=>restWrittenMetricFirst g y 0 i j)=ᶠ[𝓝 z] (fun _=>0) :=
    hT.mono (fun y h=>h i j)
  have P : restWrittenMetricSecond g z a 0 i j=0 := by
    unfold restWrittenMetricSecond chartPartial
    rw [E.fderiv_eq]
    simp
  exact ⟨P,(rest_actual_written_second_derivatives_commute g z hg 0 a i j).trans P⟩

theorem rest_written_stationary_principal_is_spatial
    (g : Cov2) (z : SpaceTimeModel)
    (hg : ∀ i j,ContDiffAt ℝ 2 (fun y=>g y i j) z)
    (hT : ∀ᶠ y in 𝓝 z,∀ i j,restWrittenMetricFirst g y 0 i j=0)
    (i j : Ix4) :
    restHarmonicContract (restWrittenMetricInv g z) (fun a k=>restWrittenMetricSecond g z a k i j)=
      ∑ a : Ix3,∑ k : Ix3,restWrittenMetricInv g z a.succ k.succ*
        restWrittenMetricSecond g z a.succ k.succ i j := by
  let f (a k : Ix4) := restWrittenMetricInv g z a k*restWrittenMetricSecond g z a k i j
  have P (a : Ix4) : f a 0=0 := by
    unfold f
    rw [(rest_written_stationary_time_Hessian_zero g z hg hT a i j).1,mul_zero]
  have Q (k : Ix4) : f 0 k=0 := by
    unfold f
    rw [(rest_written_stationary_time_Hessian_zero g z hg hT k i j).2,mul_zero]
  have H (a : Ix4) : (∑ k : Ix4,f a k)=(∑ k : Ix3,f a k.succ) := by
    rw [Fin.sum_univ_succ,P,zero_add]
  change (∑ a : Ix4,∑ k : Ix4,f a k)=(∑ a : Ix3,∑ k : Ix3,f a.succ k.succ)
  simp_rw [H]
  rw [Fin.sum_univ_succ]
  simp only [Q,Finset.sum_const_zero,zero_add]

def restWrittenEuclideanDefect (g : Cov2) (z : SpaceTimeModel) (i j : Ix4) : ℝ :=
  ∑ a : Ix3,∑ k : Ix3,((if a=k then 1 else 0)-restWrittenMetricInv g z a.succ k.succ)*
    restWrittenMetricSecond g z a.succ k.succ i j

theorem rest_written_spatial_trace_plus_defect (g : Cov2) (z : SpaceTimeModel) (i j : Ix4) :
    (∑ a : Ix3,restWrittenMetricSecond g z a.succ a.succ i j)=
      (∑ a : Ix3,∑ k : Ix3,restWrittenMetricInv g z a.succ k.succ*
        restWrittenMetricSecond g z a.succ k.succ i j)+restWrittenEuclideanDefect g z i j := by
  have H : (∑ a : Ix3,restWrittenMetricSecond g z a.succ a.succ i j)=
      ∑ a : Ix3,∑ k : Ix3,(if a=k then (1:ℝ) else 0)*restWrittenMetricSecond g z a.succ k.succ i j := by
    refine Finset.sum_congr rfl (fun a _=>?_ )
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ h
      simp [Ne.symm h]
    · simp
  unfold restWrittenEuclideanDefect
  simp only [sub_mul,Finset.sum_sub_distrib]
  rw [H]
  ring

theorem rest_actual_harmonic_Einstein_same_spatial_Laplacian
    (g F : Cov2) (W : SpaceModel→ℝ) (c s : ℝ) (x : SpaceModel) (i j : Ix4)
    (U : Set SpaceModel) (V : Set SpaceTimeModel) (hU : IsOpen U) (hV : IsOpen V)
    (hx : x∈U) (hm : MapsTo (restTimeWrittenSlice s) U V)
    (hRead : ∀ y∈U,W y=g (restTimeWrittenSlice s y) i j-c)
    (hg : ∀ y∈V,∀ i j,ContDiffAt ℝ ∞ (fun z=>g z i j) y)
    (hs : ∀ y,(g y).transpose=g y)
    (hd : ∀ y∈V,(g y).det<0)
    (hT : ∀ y∈V,∀ i j,restWrittenMetricFirst g y 0 i j=0)
    (hdiv : ∀ y∈V,∀ j,(∑ i : Ix4,chartPartial
      (fun v=>originalHarmonicDensityInverse g v i j) y i)=0)
    (he : EinsteinMaxwellAt g F (restTimeWrittenSlice s x)) :
    let z := restTimeWrittenSlice s x
    graphCoreLaplacian W x=2*restWrittenNonprincipalRicci g z i j-
      restWrittenHarmonicProduct g z i j-restWrittenHarmonicProduct g z j i-4*emStress g F z i j+
      restWrittenEuclideanDefect g z i j := by
  let z := restTimeWrittenSlice s x
  have Z : z∈V := hm hx
  have Ne : ∀ᶠ y in 𝓝 z,y∈V := hV.mem_nhds Z
  have G (a k : Ix4) : ContDiffAt ℝ 2 (fun v=>g v a k) z := (hg z Z a k).of_le (by simp)
  have H := rest_actual_written_harmonic_Einstein_from_physical_density g F z i j
    (Ne.mono hg) hs (Ne.mono hd) (Ne.mono hdiv) he
  rw [rest_written_stationary_principal_is_spatial g z G (Ne.mono hT)] at H
  unfold graphCoreLaplacian
  simp_rw [rest_actual_same_scalar_cartesian_Hessian (fun y=>g y i j) W c s x U V hU hV hx hm hRead
    (fun y hy=>(hg y hy i j).of_le (by simp))]
  change (∑ a : Ix3,restWrittenMetricSecond g z a.succ a.succ i j)=_
  rw [rest_written_spatial_trace_plus_defect,H]

#print axioms rest_actual_same_scalar_cartesian_Hessian
#print axioms rest_written_stationary_principal_is_spatial
#print axioms rest_actual_harmonic_Einstein_same_spatial_Laplacian
end
end EMClassification.Tod3.RestHarmonic
