import integration_tod3.RestActualLapseNearestContact

/-! If the top level of a genuine local lapse is not locally
constant, the nearest top point to a nearby lower point gives an
actual closed annulus, tangent to the top set only on its outer
sphere. The inner sphere has a genuine uniform gap. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem rest_mass_actual_lapse_top_level_selects_contact_annulus
    (u : SpaceModel→ℝ) (p : SpaceModel) (r c : ℝ)
    (r0 : 0<r) (Uc : ContinuousOn u (Metric.ball p r))
    (B : ∀ x∈Metric.ball p r,u x≤c)
    (pC : u p=c) (no : ¬ (∀ᶠ x in 𝓝 p,u x=c)) :
    ∃ y x : SpaceModel,∃ R δ : ℝ,
      0<R ∧ 0<δ ∧ y∈Metric.ball p r ∧ x∈Metric.ball p r ∧ ‖x-y‖=R ∧
      (∀ z∈Metric.closedBall y R,z∈Metric.ball p r) ∧ IsLocalMax u x ∧ u x=c ∧
      (∀ z,‖z-y‖=R→u z≤c) ∧ ∀ z,‖z-y‖=R/2→u z≤c-δ := by
  obtain ⟨y,x,R,R0,yR,xB,Rx,insideB,xM,zL,strictInner⟩ :=
    rest_mass_actual_lapse_top_level_nearest_contact_ball u p r c r0 Uc B pC no
  let S := Metric.sphere y (R/2)
  have H (z : SpaceModel) (hz : z∈S) : ‖z-y‖=R/2 := by
    have E := Metric.mem_sphere.mp hz
    rwa [dist_eq_norm] at E
  have SB (z : SpaceModel) (hz : z∈S) : z∈Metric.ball p r := by
    apply insideB z
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm,H z hz]
    linarith
  have Sn : S.Nonempty := by
    let q := y+(1/2:ℝ) • (x-y)
    refine ⟨q,Metric.mem_sphere.mpr ?_⟩
    rw [dist_eq_norm]
    have qy : q-y=(1/2:ℝ) • (x-y) := by unfold q; abel
    rw [qy,norm_smul,Rx,Real.norm_of_nonneg (by norm_num)]
    ring
  obtain ⟨z,zS,zM⟩ := (isCompact_sphere y (R/2)).exists_isMaxOn (f:=u) Sn (Uc.mono SB)
  have Z : u z<c := strictInner z ((H z zS).trans_lt (half_lt_self R0))
  let δ := c-u z
  refine ⟨y,x,R,δ,R0,sub_pos.mpr Z,yR,xB,Rx,insideB,xM,zL,?_,?_⟩
  · intro z eq
    exact B z (insideB z (Metric.mem_closedBall.mpr (by rw [dist_eq_norm,eq])))
  · intro t eq
    have tS : t∈S := Metric.mem_sphere.mpr (by rwa [dist_eq_norm])
    calc
      u t≤u z := zM tS
      _=c-δ := by unfold δ; ring

#print axioms rest_mass_actual_lapse_top_level_selects_contact_annulus
end
end EMClassification.Tod3.RestHarmonic
