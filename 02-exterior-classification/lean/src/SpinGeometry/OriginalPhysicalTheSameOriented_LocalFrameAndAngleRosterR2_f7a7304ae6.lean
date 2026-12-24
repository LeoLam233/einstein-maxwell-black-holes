import C30RSeatSpin.OriginalPhysicalTheSameSimplyConnectedAngularCarrierOrientsItsOwnActualChartDifferentialsR3
import C30RSeatSpin.OriginalPhysicalEveryTrueMeasuredAngularRoomHasItsOwnOrthonormalAngleLineInTheSameNativeDirectionBundleR2

/-! Around every point take an actual small open ball in its old chart,
wholly in the place where the actual handedness is fixed. The local
frames and whole angle-line parametrizations use that precise chart,
the same measured tangent bundle, and no external sphere frame. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology Bundle
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ang" => OriginalNativeAnglePlane
local notation "Jℝ" => 𝓘(ℝ,OriginalNativeAnglePlane)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Ang X] [IsManifold Jℝ ∞ X]

def actualNativeAngularRoomHomeomorph (p : X) (D : Set Ang)
    (inside : D⊆(chartAt Ang p).target) :
    ↥((chartAt Ang p).source∩(chartAt Ang p) ⁻¹' D) ≃ₜ ↥D := by
  let e := chartAt Ang p
  let f (x : ↥(e.source∩e ⁻¹' D)) : ↥D := ⟨e x.val,x.property.2⟩
  let g (y : D) : ↥(e.source∩e ⁻¹' D) :=
    ⟨e.symm y.val,e.map_target (inside y.property),by
      change e (e.symm y.val)∈D
      rw [e.right_inv (inside y.property)]
      exact y.property⟩
  refine ⟨⟨f,g,?_,?_⟩,?_,?_⟩
  · exact fun x=>Subtype.ext (e.left_inv x.property.1)
  · exact fun y=>Subtype.ext (e.right_inv (inside y.property))
  · exact (e.continuousOn.comp_continuous continuous_subtype_val (fun x=>x.property.1)).subtype_mk _
  · exact (e.symm.continuousOn.comp_continuous continuous_subtype_val (fun y=>inside y.property)).subtype_mk _

structure ActualNativeOrientedMeasuredAngularRooms
    (γ : X→Ang→L[ℝ] Ang→L[ℝ]ℝ) (K : X→Ang→Ang→L[ℝ] Ang→L[ℝ]ℝ) where
  hand : X→X→ℝ
  hand_unit : ∀ p x,hand p x*hand p x=1
  hand_difference : ∀ i j x,x∈(chartAt Ang i).source→x∈(chartAt Ang j).source→
    0<hand j x*(actualNativeAngularRechartDet i j x*hand i x)
  radius : X→ℝ
  real_radius : ∀p,0<radius p
  fits : ∀p,Metric.ball (chartAt Ang p p) (radius p)⊆(chartAt Ang p).target
  old_hand : ∀p y,y∈Metric.ball (chartAt Ang p p) (radius p)→
    hand p ((chartAt Ang p).symm y)=hand p p
  a : X→Ang→Ang
  b : X→Ang→Ang
  first_continuous : ∀p,ContinuousOn (a p) (Metric.ball (chartAt Ang p p) (radius p))
  second_continuous : ∀p,ContinuousOn (b p) (Metric.ball (chartAt Ang p p) (radius p))
  frame : ∀p y,y∈Metric.ball (chartAt Ang p p) (radius p)→
    K p y (a p y) (a p y)=1 ∧ K p y (b p y) (b p y)=1 ∧
    K p y (a p y) (b p y)=0 ∧ K p y (b p y) (a p y)=0 ∧
    0<hand p p*((a p y).1*(b p y).2-(a p y).2*(b p y).1)
  E : ∀p,C(↥(Metric.ball (chartAt Ang p p) (radius p))×ℝ,ActualMeasuredNativeAngularDirection γ)
  angle_recovery : ∀p (y : ↥(Metric.ball (chartAt Ang p p) (radius p))) t,
    (E p (y,t)).val=actualNativeAngularTangentInverse p ((chartAt Ang p).symm y.val)
      (Real.cos (Real.pi*t) • a p y.val + Real.sin (Real.pi*t) • b p y.val)
  angle_reversal : ∀p (y : ↥(Metric.ball (chartAt Ang p p) (radius p))) t,
    E p (y,t+1)=actualMeasuredNativeAngularOpposite γ (E p (y,t))

namespace ActualNativeOrientedMeasuredAngularRooms
variable {γ : X→Ang→L[ℝ] Ang→L[ℝ]ℝ} {K : X→Ang→Ang→L[ℝ] Ang→L[ℝ]ℝ}
variable (S : ActualNativeOrientedMeasuredAngularRooms γ K)

def D (p : X) : Set Ang := Metric.ball (chartAt Ang p p) (S.radius p)

def U (p : X) : Set X := (chartAt Ang p).source ∩ (chartAt Ang p) ⁻¹' S.D p

def e (p : X) : ↥(S.U p) ≃ₜ ↥(S.D p) := actualNativeAngularRoomHomeomorph p (S.D p) (S.fits p)

theorem open_U (p : X) : IsOpen (S.U p) :=
  (chartAt Ang p).continuousOn.isOpen_inter_preimage (chartAt Ang p).open_source Metric.isOpen_ball

def origin (p : X) : ↥(S.U p) := ⟨p,mem_chart_source Ang p,Metric.mem_ball_self (S.real_radius p)⟩

theorem trueRoomContractible (p : X) : ContractibleSpace ↥(S.U p) :=
  (S.e p).contractibleSpace_iff.mpr
    ((convex_ball (chartAt Ang p p) (S.radius p)).contractibleSpace
      ⟨chartAt Ang p p,Metric.mem_ball_self (S.real_radius p)⟩)

theorem trueRoomLocallyPathConnected (p : X) : LocallyPathConnectedSpace ↥(S.U p) := by
  letI : LocallyPathConnectedSpace ↥(S.D p) :=
    (convex_ball (chartAt Ang p p) (S.radius p)).locallyPathConnectedSpace
  exact (S.e p).isOpenEmbedding.locallyPathConnectedSpace

def angle (p : X) : C(↥(S.U p)×ℝ,ActualMeasuredNativeAngularDirection γ) :=
  (S.E p).comp ⟨fun q=>(S.e p q.1,q.2),((S.e p).continuous.comp continuous_fst).prodMk continuous_snd⟩

theorem angleReads (p : X) (x : ↥(S.U p)) (t : ℝ) :
    (S.angle p (x,t)).val =
      actualNativeAngularTangentInverse p x.val
        (Real.cos (Real.pi*t) • S.a p (chartAt Ang p x.val) +
          Real.sin (Real.pi*t) • S.b p (chartAt Ang p x.val)) := by
  have H := S.angle_recovery p (S.e p x) t
  change _=actualNativeAngularTangentInverse p ((chartAt Ang p).symm (chartAt Ang p x.val)) _
    at H
  rw [(chartAt Ang p).left_inv x.property.1] at H
  exact H

theorem angleHalf (p : X) (x : ↥(S.U p)) (t : ℝ) :
    S.angle p (x,t+1)=actualMeasuredNativeAngularOpposite γ (S.angle p (x,t)) :=
  S.angle_reversal p (S.e p x) t

end ActualNativeOrientedMeasuredAngularRooms

theorem the_same_true_oriented_measured_angular_carrier_supplies_its_actual_covered_contractible_local_frame_and_angle_roster
    [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
    (γ : X→Ang→L[ℝ] Ang→L[ℝ]ℝ) (positive : ∀ x (v : Ang), v≠0 → 0<γ x v v)
    (symmetric : ∀x (u v : Ang),γ x u v=γ x v u)
    (K : X→Ang→Ang→L[ℝ] Ang→L[ℝ]ℝ)
    (cts : ∀ p u v,ContinuousOn (fun y=>K p y u v) (chartAt Ang p).target)
    (read : ∀ p x,x∈(chartAt Ang p).source→∀ u v : Ang,
      γ x (mfderiv Jℝ Jℝ (chartAt Ang p).symm (chartAt Ang p x) u)
        (mfderiv Jℝ Jℝ (chartAt Ang p).symm (chartAt Ang p x) v)=K p (chartAt Ang p x) u v)
    (base : X) :
    Nonempty (ActualNativeOrientedMeasuredAngularRooms γ K) := by
  classical
  obtain ⟨hand,hunit,hlocal,hpos⟩ :=
    the_true_simply_connected_angular_carrier_orients_the_same_native_differential_atlas_by_its_actual_locally_constant_hands base
  have small (p : X) : ∃ r : ℝ,0<r ∧ Metric.ball (chartAt Ang p p) r⊆(chartAt Ang p).target ∧
      ∀y,y∈Metric.ball (chartAt Ang p p) r→hand p ((chartAt Ang p).symm y)=hand p p := by
    let e := chartAt Ang p
    have hp : p∈e.source := mem_chart_source _ _
    have ho := e.open_target.mem_nhds (e.map_source hp)
    have ct : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
      have eq := (e.continuousAt_symm (e.map_source hp)).tendsto
      rw [e.left_inv hp] at eq
      exact eq
    have near := (hlocal p p hp).comp_tendsto ct
    have own : {y : Ang | y∈e.target ∧ hand p (e.symm y)=hand p p} ∈ 𝓝 (e p) := by
      filter_upwards [ho,near] with y a b
      exact ⟨a,b⟩
    obtain ⟨r,rp,inc⟩ := Metric.mem_nhds_iff.mp own
    exact ⟨r,rp,fun _ h=>(inc h).1,fun _ h=>(inc h).2⟩
  choose r rp into held using small
  have kk (p x : X) (hx : x∈(chartAt Ang p).source) (u v : Ang) :
      γ x (actualNativeAngularTangentInverse p x u).2 (actualNativeAngularTangentInverse p x v).2 =
        K p (chartAt Ang p x) u v := by
    rw [(actual_native_tangent_columns_in_the_old_angular_room_and_the_inverse_are_the_real_two_chart_derivatives p x hx u
      (actualNativeAngularTangentInverse p x u) rfl).1,
      (actual_native_tangent_columns_in_the_old_angular_room_and_the_inverse_are_the_real_two_chart_derivatives p x hx v
      (actualNativeAngularTangentInverse p x v) rfl).1]
    exact read p x hx u v
  have basisK (p : X) (y : Ang) (hy : y∈(chartAt Ang p).target) :
      (∀v : Ang,v≠0→0<K p y v v) ∧ ∀u v : Ang,K p y u v=K p y v u := by
    let e := chartAt Ang p
    let x := e.symm y
    let T := actualNativeAngularTangentTrivialization p
    have hx : x∈e.source := e.map_target hy
    have hy' : e x=y := e.right_inv hy
    have matched (u v : Ang) :
        γ x (T.symm x u) (T.symm x v)=K p y u v := by
      refine (kk p x hx u v).trans ?_
      change K p (e x) u v=K p y u v
      rw [hy']
    refine ⟨?_,?_⟩
    · intro v nv
      have no : T.symm x v≠0 := by
        intro zero
        apply nv
        have j := congrArg (T.continuousLinearMapAt ℝ x) zero
        rw [←T.symmL_apply (R:=ℝ) (show x∈T.baseSet from hx),T.continuousLinearMapAt_symmL (R:=ℝ)
          (show x∈T.baseSet from hx),map_zero] at j
        exact j
      rw [←matched]
      exact positive x _ no
    · intro u v
      rw [←matched u v,←matched v u]
      exact symmetric x _ _
  have each (p : X) := the_true_two_coordinate_columns_of_one_measured_angular_room_supply_an_actual_continuous_orthonormal_pair_with_the_prescribed_sign
    (Metric.ball (chartAt Ang p p) (r p)) (K p) (fun u v=>(cts p u v).mono (into p))
    (fun y hy=>(basisK p y (into p hy)).1) (fun y hy=>(basisK p y (into p hy)).2) (hand p p) (hunit p p)
  choose a b xac xbc gram using each
  have localAngle (p : X) := the_actual_orthonormal_columns_in_their_native_room_write_the_entire_real_angle_line_in_the_same_measured_unit_bundle
    γ p (Metric.ball (chartAt Ang p p) (r p)) (into p) (K p)
    (fun x hx v=>congrArg Real.sqrt (kk p x hx v v)) (a p) (b p) (xac p) (xbc p)
    (fun y hy=>let h:=gram p y hy;⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
  choose E eRead _ eFlip using localAngle
  exact ⟨⟨hand,hunit,hpos,r,rp,into,held,a,b,xac,xbc,gram,E,eRead,eFlip⟩⟩

#print axioms the_same_true_oriented_measured_angular_carrier_supplies_its_actual_covered_contractible_local_frame_and_angle_roster
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
