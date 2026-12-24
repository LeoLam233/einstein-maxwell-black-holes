import integration_tod3.StationaryActualPrimitiveAngleReceipts
import integration_tod3.StationaryActualAngleInitialValue

/-! The actual B=2 Re ℱ₂′ interface, now fed by the genuine
stationary chart primitive equations over an interval of angles.
Both interior contractions of dw and its time-angle derivative
are obtained from w(T)=1-D in this same family. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter Set StationaryRicci
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actual_registered_normsq_angle_differentiable
    (U : SpaceTimeModel→ℂ) (θ : ℝ) (x : SpaceTimeModel) :
    DifferentiableAt ℝ (fun t=>registeredAngleD U t x) θ :=
  (actual_normSq_angle_Deriv (chiAngle (U x)) (-sinAngle θ*(1-U x)) θ
    (actual_chiAngle_derivative (U x) θ)).differentiableAt

theorem actual_registered_primitive_sources_same_second
    (U : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two) (w : ℝ→SpaceTimeModel→V4)
    (Ω : Set SpaceTimeModel) (Iθ : Set ℝ) (hΩ : IsOpen Ω) (hI : IsOpen Iθ)
    (θ : ℝ) (hθ : θ∈Iθ) (x : SpaceTimeModel) (hx : x∈Ω)
    (hχ : chiAngle (U x) θ≠0)
    (hRegU : DifferentiableAt ℝ U x)
    (hwAnn : ∀ a,ContDiffAt ℝ 2 (fun p : ℝ×SpaceTimeModel=>w p.1 p.2 a) (θ,x))
    (hwNear : ∀ t∈Iθ,∀ a,DifferentiableAt ℝ (fun u=>w t u a) x)
    (hWdot : ∀ a,DifferentiableAt ℝ (fun y=>angleOneFormDot w θ y a) x)
    (hDdot : DifferentiableAt ℝ (angleScalarDot (registeredAngleD U) θ) x)
    (hWStat : ∀ t∈Iθ,∀ a,translationInvariantOn (eAxis 0) (fun u=>w t u a) Ω)
    (hW0 : ∀ t∈Iθ,∀ y∈Ω,w t y 0=1-registeredAngleD U t y)
    (hWd : ∀ t∈Iθ,∀ y∈Ω,dOne (dChartOne (fun z=>realToComplexSlot (w t z)) y)=
      thetaForm (fun z=>chiAngle (U z) t) (fun z=>star (chiAngle (U z) t))
        (fun z a b=>cAngle (H z a b) t) (fun z a b=>star (cAngle (H z a b) t)) y)
    (hWrealDiff : ∀ t∈Iθ,∀ y∈Ω,∀ a,DifferentiableAt ℝ (fun z=>w t z a) y) (i j : Ix) :
    writtenZetaExterior (actualAngleZetaField (registeredAngleD U) w θ) x i j=
      2*(registeredAngleSecond U H w θ x i j).re := by
  let D := registeredAngleD U
  let σ := actualAngleSigma D θ
  let dotD := angleScalarDot D θ
  let dotW := angleOneFormDot w θ
  have hD0 : D θ x≠0 := by
    change Complex.normSq (chiAngle (U x) θ)≠0
    exact (Complex.normSq_pos.mpr hχ).ne'
  have hDx : DifferentiableAt ℝ (D θ) x := by
    have Hχ : DifferentiableAt ℝ (fun y=>chiAngle (U y) θ) x := by
      change DifferentiableAt ℝ (fun y=>U y+cosAngle θ*(1-U y)) x
      exact hRegU.add ((differentiableAt_const _).mul ((differentiableAt_const _).sub hRegU))
    have hr : DifferentiableAt ℝ (fun y=>(chiAngle (U y) θ).re) x :=
      Complex.reCLM.differentiableAt.comp x Hχ
    have hi : DifferentiableAt ℝ (fun y=>(chiAngle (U y) θ).im) x :=
      Complex.imCLM.differentiableAt.comp x Hχ
    unfold D registeredAngleD
    simp only [Complex.normSq_apply]
    exact (hr.mul hr).add (hi.mul hi)
  have hDnear : ∀ᶠ y in 𝓝 x,D θ y≠0 :=
    hDx.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hD0)
  have hσ : DifferentiableAt ℝ σ x := by
    unfold σ actualAngleSigma
    simp only [div_eq_mul_inv]
    exact hDdot.mul ((differentiableAt_inv hD0).comp x hDx)
  have hEventI : ∀ᶠ t in 𝓝 θ,t∈Iθ := hI.mem_nhds hθ
  have hEventΩ : ∀ᶠ y in 𝓝 x,y∈Ω := hΩ.mem_nhds hx
  have normalize : (fun y=>w θ y 0)=ᶠ[𝓝 x] (fun y=>1-D θ y) :=
    hEventΩ.mono (fun y hy=>hW0 θ hθ y hy)
  have normalizeDot : (fun y=>dotW y 0)=ᶠ[𝓝 x] (fun y=> -dotD y) := by
    filter_upwards [hEventΩ] with y hy
    have eq : (fun t=>w t y 0)=ᶠ[𝓝 θ] (fun t=>1-D t y) :=
      hEventI.mono (fun t ht=>hW0 t ht y hy)
    have derivative := ((actual_registered_normsq_angle_differentiable U θ y).hasDerivAt.const_sub 1).deriv
    change deriv (fun t=>1-D t y) θ= -dotD y at derivative
    exact eq.deriv_eq.trans derivative
  have statW (a : Ix) : chartOnePartial (w θ) x 0 a=0 :=
    actual_translationInvariant_direction_zero _ _ Ω hΩ (hWStat θ hθ a)
      (fun z hz=>(hWrealDiff θ hθ z hz a).differentiableWithinAt) x hx
  have statWDot (a : Ix) : chartOnePartial dotW x 0 a=0 := by
    have hs : translationInvariantOn (eAxis 0) (fun z=>dotW z a) Ω :=
      actual_angle_stationarity_passes_to_derivative (fun t z=>w t z a) θ Ω
        (hEventI.mono (fun t ht=>hWStat t ht a))
    -- Only the directional derivative at x is needed here; the same
    -- point-wise differentiability is enough for the translation path.
    let k := fun u : ℝ=>x+u • eAxis 0
    have hk : ContinuousAt k (0:ℝ) := (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hk0 : k 0=x := by simp [k]
    have eq : (fun u=>dotW (k u) a)=ᶠ[𝓝 (0:ℝ)] (fun _=>dotW x a) := by
      have he : ∀ᶠ u in 𝓝 (0:ℝ),k u∈Ω := hk.eventually (hk0.symm ▸ hEventΩ)
      exact he.mono (fun u hu=>hs u x hx hu)
    let A := ContinuousLinearMap.toSpanSingleton ℝ (eAxis 0)
    have Aeq : (A : ℝ→SpaceTimeModel)=(fun t=>t • eAxis 0) := by funext t; simp [A]
    have Ah := (show HasFDerivAt A A (0:ℝ) from A.hasFDerivAt).hasDerivAt
    have kd : HasDerivAt k (eAxis 0) 0 := by
      have H₀ : HasDerivAt (fun t : ℝ=>t • eAxis 0) (eAxis 0) 0 :=
        by simpa only [Aeq,show A 1=eAxis 0 by simp [A]] using Ah
      exact H₀.const_add x
    have r := ((hWdot a).hasFDerivAt.comp_hasDerivAt_of_eq 0 kd hk0.symm).deriv
    change chartOnePartial dotW x 0 a=0
    unfold chartOnePartial chartPartial
    rw [←r]
    change deriv (fun u=>dotW (k u) a) 0=0
    rw [eq.deriv_eq,deriv_const]
  have hDW := actual_timeContract_of_real_stationary_exterior (w θ) (D θ) x 1 hDx
    (hwNear θ hθ) statW normalize
  have hDWdot := actual_timeContract_of_real_stationary_exterior dotW dotD x 0 hDdot hWdot statWDot
    (normalizeDot.mono (fun y hy=>by simpa only [zero_sub] using hy))
  have eqW (a b : Ix) : ∀ᶠ t in 𝓝 θ,realExteriorChart (w t) x a b=
      2*D t x*(gAngle (U x) (H x a b) t).re := by
    filter_upwards [hEventI,(actual_chiAngle_derivative (U x) θ).continuousAt.eventually
      (isOpen_compl_singleton.mem_nhds hχ)] with t ht hct
    exact actual_primitive_angle_dw_formula U H w t x (hwNear t ht) hct (hWd t ht x hx) a b
  exact actual_same_dzeta_second_physical_source U H D w θ x i j hD0 hχ
    (actual_normSq_real_denominator (chiAngle (U x) θ)) (actual_registered_normsq_angle_differentiable U θ x)
    hwAnn (hwNear θ hθ) hWdot hDx hσ hDnear eqW hDW hDWdot

#print axioms actual_registered_normsq_angle_differentiable
#print axioms actual_registered_primitive_sources_same_second
end
end EMClassification.Tod3.StationaryTransform

