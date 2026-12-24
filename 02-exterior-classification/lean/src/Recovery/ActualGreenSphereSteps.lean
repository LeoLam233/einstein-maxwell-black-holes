import integration_tod3.RecoveryActualGreenRadialTests
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Genuine scalar steps for the spherical cuts. Their derivative
is nonnegative, has mass one on the actual positive radial axis,
and vanishes away from the indicated closed shell. -/
namespace EMClassification.Tod3.Recovery
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff Interval
noncomputable section

def actualMPRadialRise (u v r : ℝ) : ℝ := Real.smoothTransition ((r-u)/(v-u))

theorem actual_MP_rise_smooth (u v : ℝ) : ContDiff ℝ ∞ (actualMPRadialRise u v) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem actual_MP_rise_zero (u v r : ℝ) (uv : u<v) (h : r≤u) :
    actualMPRadialRise u v r=0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_pos.mpr uv).le)

theorem actual_MP_rise_one (u v r : ℝ) (uv : u<v) (h : v≤r) :
    actualMPRadialRise u v r=1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr uv)).mpr (sub_le_sub_right h _))

theorem actual_MP_rise_mono (u v : ℝ) (uv : u<v) : Monotone (actualMPRadialRise u v) :=
  Real.smoothTransition.monotone.comp (fun _ _ h=>div_le_div_of_nonneg_right
    (sub_le_sub_right h _) (sub_pos.mpr uv).le)

theorem actual_MP_rise_deriv_off_shell (u v r : ℝ) (uv : u<v) (h : r∉Icc u v) :
    deriv (actualMPRadialRise u v) r=0 := by
  by_cases e : r<u
  · have Q : ∀ᶠ s in 𝓝 r,s∈Iio u := Iio_mem_nhds e
    have P : actualMPRadialRise u v=ᶠ[𝓝 r](fun _=>(0:ℝ)) :=
      Q.mono (fun s hs=>actual_MP_rise_zero u v s uv hs.le)
    rw [P.deriv_eq]
    simp
  · have p : v<r := lt_of_not_ge (fun h'=>h ⟨le_of_not_gt e,h'⟩)
    have Q : ∀ᶠ s in 𝓝 r,s∈Ioi v := Ioi_mem_nhds p
    have P : actualMPRadialRise u v=ᶠ[𝓝 r](fun _=>(1:ℝ)) :=
      Q.mono (fun s hs=>actual_MP_rise_one u v s uv hs.le)
    rw [P.deriv_eq]
    simp

theorem actual_MP_rise_deriv_mass (u v : ℝ) (u0 : 0<u) (uv : u<v) :
    Integrable (deriv (actualMPRadialRise u v)) ∧
      (∀ r,0≤deriv (actualMPRadialRise u v) r) ∧
      (∫ r in Ioi (0:ℝ),deriv (actualMPRadialRise u v) r)=1 := by
  let k := actualMPRadialRise u v
  let d := deriv k
  have k1 : ContDiff ℝ 1 k := (actual_MP_rise_smooth u v).of_le (by simp)
  have dc : Continuous d := ((k1.fderiv_right (m:=0) (by simp)).clm_apply
    (contDiff_const (c:=(1:ℝ)))).continuous
  have Z (r : ℝ) (hr : r∉Icc u v) : d r=0 := actual_MP_rise_deriv_off_shell u v r uv hr
  have dk : HasCompactSupport d := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun r hr=>by by_contra n; exact hr (Z r n)) isClosed_Icc)
  refine ⟨dc.integrable_of_hasCompactSupport dk,fun r=>(actual_MP_rise_mono u v uv).deriv_nonneg,?_⟩
  have D : ∀ r,HasDerivAt k (d r) r :=
    fun r=>((actual_MP_rise_smooth u v).differentiable (by simp) r).hasDerivAt
  have F := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=u) (b:=v) (fun r _=>D r) (dc.intervalIntegrable u v)
  rw [intervalIntegral.integral_of_le uv.le] at F
  have P : (Ioi (0:ℝ)).indicator d=(Icc u v).indicator d := by
    funext r
    by_cases h : r∈Icc u v
    · have t : r∈Ioi (0:ℝ) := u0.trans_le h.1
      rw [indicator_of_mem h,indicator_of_mem t]
    · rw [indicator_of_notMem h]
      by_cases t : r∈Ioi (0:ℝ)
      · rw [indicator_of_mem t,Z r h]
      · rw [indicator_of_notMem t]
  change (∫ r in Ioi (0:ℝ),d r)=1
  rw [←integral_indicator measurableSet_Ioi,P,integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc,F]
  change actualMPRadialRise u v v-actualMPRadialRise u v u=1
  rw [actual_MP_rise_one u v v uv le_rfl,actual_MP_rise_zero u v u uv le_rfl,sub_zero]

theorem actual_MP_distance_rise_smooth (a : SpaceModel) (u v : ℝ) (u0 : 0<u) (uv : u<v) :
    ContDiff ℝ ∞ (actualMPDistanceCutoff a (actualMPRadialRise u v)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x=a
  · subst x
    have Z : ∀ᶠ y : SpaceModel in 𝓝 a,‖y-a‖<u := by
      have B : ∀ᶠ y in 𝓝 a,y∈ball a u := ball_mem_nhds a u0
      exact B.mono (fun y hy=>by simpa only [mem_ball,dist_eq_norm] using hy)
    exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      (Z.mono (fun y hy=>actual_MP_rise_zero u v ‖y-a‖ uv hy.le))
  · have c : ContDiff ℝ ∞ (fun y : SpaceModel=>y-a) := contDiff_id.sub contDiff_const
    have n := (contDiffAt_norm ℝ (sub_ne_zero.mpr hx)).comp x c.contDiffAt
    exact (actual_MP_rise_smooth u v).contDiffAt.comp x n

theorem actual_MP_distance_rise_fderiv_off_closed_shell
    (a x : SpaceModel) (u v : ℝ) (_u0 : 0<u) (uv : u<v) (h : ‖x-a‖∉Icc u v) :
    fderiv ℝ (actualMPDistanceCutoff a (actualMPRadialRise u v)) x=0 := by
  let r := fun y : SpaceModel=>‖y-a‖
  let g := actualMPDistanceCutoff a (actualMPRadialRise u v)
  have c : Continuous r := (continuous_id.sub continuous_const).norm
  by_cases e : r x<u
  · have E : g=ᶠ[𝓝 x](fun _=>(0:ℝ)) :=
      (c.continuousAt.eventually (Iio_mem_nhds e)).mono
        (fun y hy=>actual_MP_rise_zero u v _ uv hy.le)
    exact E.fderiv_eq.trans ((hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv)
  · have p : v<r x := lt_of_not_ge (fun b=>h ⟨le_of_not_gt e,b⟩)
    have E : g=ᶠ[𝓝 x](fun _=>(1:ℝ)) :=
      (c.continuousAt.eventually (Ioi_mem_nhds p)).mono
        (fun y hy=>actual_MP_rise_one u v _ uv hy.le)
    exact E.fderiv_eq.trans ((hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).fderiv)

#print axioms actual_MP_rise_deriv_mass
#print axioms actual_MP_distance_rise_smooth
#print axioms actual_MP_distance_rise_fderiv_off_closed_shell
end
end EMClassification.Tod3.Recovery
