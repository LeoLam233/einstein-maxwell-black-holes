import TOD6_OTHER_END_ACTUAL_STATIONARY_SWEEP_SPACELIKE_ALGEBRA
open Set
namespace EMClassification
noncomputable section
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The genuine lapse and raised shift give the positive form of the
original stationary swept graph on its actual plane tangent. -/
theorem other_end_same_native_swept_plane_tangent_is_spacelike
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (G : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (hB : ∀ u v, B u v = B v u) (hG : ∀ u v, G u v = G v u)
    (hPos : ∀ u ≠ 0, 0 < G u u)
    (J : X →L[ℝ] V) (n T : V) (N : ℝ) (Y ν : X)
    (hUnit : B n n = -1) (hOrth : ∀ u, B n (J u) = 0)
    (hPull : ∀ u v, B (J u) (J v) = G u v)
    (hT : T = N • n + J Y)
    (hν : G ν ν = 1) (hMargin : |N| < G Y ν)
    (w : X) (hw : G ν w = 0) (c : ℝ) (hNonzero : c ≠ 0 ∨ w ≠ 0) :
    0 < B (c • T + J w) (c • T + J w) := by
  let p := G Y ν
  let Z := Y-p • ν
  have hZ : G ν Z = 0 := by
    change G ν (Y-p • ν) = 0
    simp only [map_sub,map_smul,smul_eq_mul,hν,mul_one]
    exact sub_eq_zero.mpr (hG ν Y)
  have hZT : G ν (w+c • Z) = 0 := by
    simp only [map_add,map_smul,smul_eq_mul,hZ,hw,mul_zero,add_zero]
  have hEqv : c • T + J w = (c*N) • n + J ((c*p) • ν + (w+c • Z)) := by
    have hVec : (c*p) • ν + (w+c • Z) = c • Y + w := by
      simp only [Z,smul_sub,smul_smul]
      abel
    rw [hVec,hT]
    simp only [map_add,map_smul,smul_add,smul_smul]
    abel
  have hOrth' (u : X) : B (J u) n = 0 := (hB _ _).trans (hOrth u)
  let W := (c*p) • ν + (w+c • Z)
  have hX : B ((c*N) • n + J W) ((c*N) • n + J W) = -(c*N)^2 + G W W := by
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      hUnit,hOrth,hOrth',hPull,mul_zero,zero_add,add_zero]
    ring
  have hY : G W W = (c*p)^2 + G (w+c • Z) (w+c • Z) := by
    let v := w+c • Z
    have hv : G ν v = 0 := hZT
    have hv' : G v ν = 0 := (hG _ _).trans hv
    change G ((c*p) • ν+v) ((c*p) • ν+v) = (c*p)^2 + G v v
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,hν]
    change (c*p) * ((c*p)*1+G v ν) + ((c*p)*G ν v+G v v) = _
    rw [hv,hv']
    ring
  rw [hEqv]
  change 0 < B ((c*N) • n+J W) ((c*N) • n+J W)
  rw [hX,hY]
  have hFinal := other_end_stationary_sweep_positive_quadratic G hPos p N hMargin Z w c hNonzero
  linarith only [hFinal,show -(c*N)^2+((c*p)^2+G (w+c • Z) (w+c • Z)) =
    c^2*(p^2-N^2)+G (w+c • Z) (w+c • Z) by ring]

end
end EMClassification
#print axioms EMClassification.other_end_same_native_swept_plane_tangent_is_spacelike



