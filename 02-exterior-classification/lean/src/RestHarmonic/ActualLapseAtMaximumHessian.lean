import integration_tod3.RestActualLapsePrincipalDrift
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A true local maximum has nonpositive second derivative in
every actual written direction. The one-dimensional claim is
proved by two applications of the ordinary mean value theorem,
using only the local smooth germ. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_mass_real_second_derivative_nonpositive_at_local_max
    (f : ℝ→ℝ) (hmax : IsLocalMax f 0) (F : ContDiffAt ℝ ∞ f 0) :
    deriv (deriv f) 0≤0 := by
  let d := deriv f
  have D : ContDiffAt ℝ ∞ d 0 :=
    (F.fderiv_right (m:=∞) (by simp)).clm_apply
      (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ=>(1:ℝ)) 0)
  have DD : ContinuousAt (deriv d) 0 :=
    ((D.fderiv_right (m:=∞) (by simp)).clm_apply
      (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ=>(1:ℝ)) 0)).continuousAt
  have d0 : d 0=0 := by
    change fderiv ℝ f (0:ℝ) 1=0
    rw [hmax.fderiv_eq_zero]
    rfl
  by_contra h
  have pos : 0<deriv d 0 := lt_of_not_ge h
  have near : ∀ᶠ t in 𝓝 (0:ℝ),ContinuousAt f t ∧ ContinuousAt d t ∧ 0<deriv d t ∧ f t≤f 0 := by
    have fc := (F.of_le (show (1:WithTop ENat)≤∞ by simp)).eventually (by simp)
    have dc := (D.of_le (show (1:WithTop ENat)≤∞ by simp)).eventually (by simp)
    filter_upwards [fc,dc,DD.eventually (Ioi_mem_nhds pos),hmax] with t ft dt q tmax
    exact ⟨ft.continuousAt,dt.continuousAt,q,tmax⟩
  obtain ⟨r,r0,hr⟩ := Metric.mem_nhds_iff.mp near
  let b := r/2
  have b0 : 0<b := half_pos r0
  have H (t : ℝ) (ht : t∈Icc 0 b) :
      ContinuousAt f t ∧ ContinuousAt d t ∧ 0<deriv d t ∧ f t≤f 0 := by
    apply hr
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt (half_lt_self r0)
  have M : StrictMonoOn d (Icc 0 b) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 b) (fun t ht=>(H t ht).2.1.continuousWithinAt)
      (fun t ht=>(H t (interior_subset ht)).2.2.1)
  have bc : (0:ℝ)∈Icc 0 b := ⟨le_rfl,b0.le⟩
  have BM : StrictMonoOn f (Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 b)
      (fun t ht=>(H t ht).1.continuousWithinAt)
    intro t ht
    have S := M bc (interior_subset ht) ((by
      have E : t∈Ioo (0:ℝ) b := by simpa only [interior_Icc] using ht
      exact E.1) : 0<t)
    rw [d0] at S
    exact S
  have q : b∈Icc 0 b := ⟨b0.le,le_rfl⟩
  exact not_lt_of_ge (H b q).2.2.2 (BM bc q b0)

theorem rest_mass_actual_directional_hessian_nonpositive_at_local_max
    (u : SpaceModel→ℝ) (x v : SpaceModel) (U : ContDiffAt ℝ ∞ u x)
    (m : IsLocalMax u x) : fderiv ℝ (fderiv ℝ u) x v v≤0 := by
  let l := fun s : ℝ=>x+s • v
  let q := fun s=>u (l s)
  have l0 : l 0=x := by simp [l]
  have lD (s : ℝ) : HasDerivAt l v s := by
    simpa only [l,one_smul] using ((hasDerivAt_id' s).smul_const v).const_add x
  have L : ContDiff ℝ ∞ l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have U' : ContDiffAt ℝ ∞ u (l 0) := l0.symm ▸ U
  have Q : ContDiffAt ℝ ∞ q 0 := U'.comp 0 L.contDiffAt
  have T : Tendsto l (𝓝 (0:ℝ)) (𝓝 x) := by
    have P : Tendsto l (𝓝 (0:ℝ)) (𝓝 (l 0)) := (L.continuous.continuousAt (x:=0)).tendsto
    rwa [l0] at P
  have hmax : IsLocalMax q 0 := by
    change ∀ᶠ s in 𝓝 (0:ℝ),u (l s)≤u (l 0)
    rw [l0]
    exact T.eventually m
  have near : ∀ᶠ s in 𝓝 (0:ℝ),DifferentiableAt ℝ u (l s) := by
    exact T.eventually (((U.of_le (show (1:WithTop ENat)≤∞ by simp)).eventually (by simp)).mono
      (fun _ h=>h.differentiableAt (by simp)))
  have E : deriv q=ᶠ[𝓝 (0:ℝ)](fun s=>fderiv ℝ u (l s) v) :=
    near.mono (fun s hs=>(hs.hasFDerivAt.comp_hasDerivAt s (lD s)).deriv)
  have S : DifferentiableAt ℝ (fun z=>fderiv ℝ u z v) x :=
    ((U.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have H : HasDerivAt (fun s=>fderiv ℝ u (l s) v)
      (fderiv ℝ (fun z=>fderiv ℝ u z v) x v) 0 :=
    S.hasFDerivAt.comp_hasDerivAt_of_eq 0 (lD 0) l0.symm
  have Dv : fderiv ℝ (fun z=>fderiv ℝ u z v) x v=fderiv ℝ (fderiv ℝ u) x v v := by
    have T := ((U.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const (𝕜:=ℝ) v x)
    rw [T.fderiv]
    simp
  have J := rest_mass_real_second_derivative_nonpositive_at_local_max q hmax Q
  rw [E.deriv_eq,H.deriv,Dv] at J
  exact J

#print axioms rest_mass_real_second_derivative_nonpositive_at_local_max
#print axioms rest_mass_actual_directional_hessian_nonpositive_at_local_max
end
end EMClassification.Tod3.RestHarmonic
