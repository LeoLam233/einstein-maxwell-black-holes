import integration_tod3.RestActualLapseEllipticAtMaximum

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
set_option maxRecDepth 2200

theorem rest_mass_actual_lapse_top_level_nearest_contact_ball
    (u : SpaceModel→ℝ) (p : SpaceModel) (r c : ℝ)
    (r0 : 0<r) (Uc : ContinuousOn u (Metric.ball p r))
    (B : ∀ x∈Metric.ball p r,u x≤c)
    (pC : u p=c) (no : ¬ (∀ᶠ x in 𝓝 p,u x=c)) :
    ∃ y x : SpaceModel,∃ R : ℝ,
      0<R ∧ y∈Metric.ball p r ∧ x∈Metric.ball p r ∧ ‖x-y‖=R ∧
      (∀ z∈Metric.closedBall y R,z∈Metric.ball p r) ∧ IsLocalMax u x ∧ u x=c ∧
      ∀ z,‖z-y‖<R→u z<c := by
  let T := Metric.closedBall p (r/2)
  have sub (z : SpaceModel) (hz : z∈T) : z∈Metric.ball p r :=
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self r0))
  have near : ¬ Metric.ball p (r/4)⊆{z | u z=c} := by
    intro H
    apply no
    have Hb : ∀ᶠ z in 𝓝 p,z∈Metric.ball p (r/4) := Metric.ball_mem_nhds p (by positivity)
    exact Hb.mono (fun z hz=>H hz)
  obtain ⟨y,yb,yC⟩ := Set.not_subset.mp near
  have yd : dist y p<r/4 := Metric.mem_ball.mp yb
  have yR : y∈Metric.ball p r := Metric.mem_ball.mpr (yd.trans (by linarith))
  have ylt : u y<c := lt_of_le_of_ne (B y yR) yC
  let L : Set SpaceModel := {z | z∈T ∧ u z=c}
  have Lclosed : IsClosed L := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    by_cases zT : z∈T
    · have U : u z≠c := fun E=>hz ⟨zT,E⟩
      have h : {a : ℝ | a≠c}∈𝓝 (u z) :=
        (isClosed_singleton.isOpen_compl : IsOpen ({c}ᶜ : Set ℝ)).mem_nhds U
      have hC : ContinuousWithinAt u T z := (Uc.mono sub) z zT
      have H : ∀ᶠ w in 𝓝[T] z,u w≠c := hC.eventually h
      rw [eventually_nhdsWithin_iff] at H
      have J : ∀ᶠ w in 𝓝 z,w∉L := H.mono (fun w hw wL=>hw wL.1 wL.2)
      exact J
    · have J : ∀ᶠ w in 𝓝 z,w∉T := isClosed_closedBall.isOpen_compl.mem_nhds zT
      have K : ∀ᶠ w in 𝓝 z,w∉L := J.mono (fun w hw wL=>hw wL.1)
      exact K
  have LC : IsCompact L := (isCompact_closedBall p (r/2)).of_isClosed_subset Lclosed (fun _ h=>h.1)
  have pT : p∈T := Metric.mem_closedBall_self (by positivity)
  have pL : p∈L := ⟨pT,pC⟩
  let D : SpaceModel→ℝ := fun z=>dist z y
  have DC : Continuous D := continuous_id.dist continuous_const
  obtain ⟨x,zL,zmin⟩ := LC.exists_isMinOn (f:=D) ⟨p,pL⟩ DC.continuousOn
  let R := dist x y
  have Rx : ‖x-y‖=R := (dist_eq_norm x y).symm
  have Rb : R≤dist p y := zmin pL
  have R0 : 0<R := by
    apply dist_pos.mpr
    intro e
    have X : u x=c := zL.2
    rw [e] at X
    exact (ne_of_lt ylt) X
  have insideT (z : SpaceModel) (hb : z∈Metric.closedBall y R) : z∈T := by
    apply Metric.mem_closedBall.mpr
    have Rq : R<r/4 := Rb.trans_lt (by rwa [dist_comm])
    have J := dist_triangle z y p
    have rJ := Metric.mem_closedBall.mp hb
    linarith only [J,rJ,Rq,yd]
  have insideB (z : SpaceModel) (hb : z∈Metric.closedBall y R) : z∈Metric.ball p r :=
    sub z (insideT z hb)
  have xB := sub x zL.1
  have xM : IsLocalMax u x := by
    change ∀ᶠ z in 𝓝 x,u z≤u x
    rw [show u x=c from zL.2]
    have Xn : ∀ᶠ z in 𝓝 x,z∈Metric.ball p r := Metric.isOpen_ball.mem_nhds xB
    exact Xn.mono (fun z hz=>B z hz)
  have strictInner (z : SpaceModel) (hz : ‖z-y‖<R) : u z<c := by
    have zb : z∈Metric.closedBall y R := Metric.mem_closedBall.mpr
      (by rw [dist_eq_norm]; exact hz.le)
    have Q := B z (insideB z zb)
    apply lt_of_le_of_ne Q
    intro q
    have tL : z∈L := ⟨insideT z zb,q⟩
    have E : R≤dist z y := zmin tL
    rw [dist_eq_norm] at E
    exact not_lt_of_ge E hz
  exact ⟨y,x,R,R0,yR,xB,Rx,insideB,xM,zL.2,strictInner⟩

#print axioms rest_mass_actual_lapse_top_level_nearest_contact_ball
end
end EMClassification.Tod3.RestHarmonic
