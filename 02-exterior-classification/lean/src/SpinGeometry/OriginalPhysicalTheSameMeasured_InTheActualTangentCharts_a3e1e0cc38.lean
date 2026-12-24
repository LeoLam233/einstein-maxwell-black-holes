import C30RSeatSpin.OriginalPhysicalTheSameOrientedMeasuredAngularManifoldHasItsOwnCoveredTrueLocalFrameAndAngleRosterR2
import C30RSeatSpin.OriginalPhysicalTheSameAngularTangentInversesTransportTheirOwnMeasuredPairsAndActualOrientationAcrossEveryTrueOverlap
import C30RSeatSpin.OriginalPhysicalTheSameTopologicalAngularSphereAndItsMeasuredTangentDirectionsGiveTheWholeTrueOddSpinRotationR2

/-! The overlap matrix is the actual derivative between the same old
native tangent frames, measured with their original common metric and
actual orientation. The additional stable line is kept fixed. The
sphere marking contributes only an auxiliary odd direction map to
choose the coherent quaternion signs; it is never differentiated. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Topology PairedGeometry SpinClifford
open scoped Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "Ang" => OriginalNativeAnglePlane
local notation "Jℝ" => 𝓘(ℝ,OriginalNativeAnglePlane)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace Ang X] [IsManifold Jℝ ∞ X]

namespace ActualNativeOrientedMeasuredAngularRooms
variable {γ : X→Ang→L[ℝ] Ang→L[ℝ]ℝ} {K : X→Ang→Ang→L[ℝ] Ang→L[ℝ]ℝ}
variable (S : ActualNativeOrientedMeasuredAngularRooms γ K)

def physicalA (i x : X) : Ang := S.a i (chartAt Ang i x)
def physicalB (i x : X) : Ang := S.b i (chartAt Ang i x)

def measuredOverlapCos (i j x : X) : ℝ :=
  K i (chartAt Ang i x) (S.physicalA i x) (actualNativeAngularRechartDerivative j i x (S.physicalA j x))

def measuredOverlapSin (i j x : X) : ℝ :=
  K i (chartAt Ang i x) (S.physicalB i x) (actualNativeAngularRechartDerivative j i x (S.physicalA j x))

def measuredStableOverlap (i j x : X) : SpinRealMatrix :=
  actualNativeStableAngleBlock (S.measuredOverlapCos i j x) (S.measuredOverlapSin i j x)

theorem sameNativeMeasuredTwoFrameOverlap
    (read : ∀ p x,x∈(chartAt Ang p).source→∀ u v : Ang,
      γ x (mfderiv Jℝ Jℝ (chartAt Ang p).symm (chartAt Ang p x) u)
        (mfderiv Jℝ Jℝ (chartAt Ang p).symm (chartAt Ang p x) v)=K p (chartAt Ang p x) u v)
    (i j x : X) (hi : x∈S.U i) (hj : x∈S.U j) :
    let D := actualNativeAngularRechartDerivative j i x
    let c := S.measuredOverlapCos i j x
    let s := S.measuredOverlapSin i j x
    c^2+s^2=1 ∧ D (S.physicalA j x)=c • S.physicalA i x+s • S.physicalB i x ∧
    D (S.physicalB j x)=(-s) • S.physicalA i x+c • S.physicalB i x ∧
    ∀θ,Real.cos (Real.pi*θ)=c→Real.sin (Real.pi*θ)=s→∀t,
      S.angle i (⟨x,hi⟩,θ+t)=S.angle j (⟨x,hj⟩,t) := by
  intro D c s
  let a := S.physicalA i x
  let b := S.physicalB i x
  let u := S.physicalA j x
  let v := S.physicalB j x
  let g := K i (chartAt Ang i x)
  let m := K j (chartAt Ang j x)
  obtain ⟨a₁,b₁,o₁,o₂,oi⟩ := S.frame i (chartAt Ang i x) hi.2
  obtain ⟨u₀,v₀,uv₀,_,oj⟩ := S.frame j (chartAt Ang j x) hj.2
  have t (w z : Ang) : g (D w) (D z)=m w z :=
    the_two_actual_old_angular_rooms_read_exactly_the_same_true_metric_after_their_actual_derivative_change γ K read j i x hj.1 hi.1 w z
  have u₁ : g (D u) (D u)=1 := (t u u).trans u₀
  have v₁ : g (D v) (D v)=1 := (t v v).trans v₀
  have ov : g (D u) (D v)=0 := (t u v).trans uv₀
  have hand_i : S.hand i x=S.hand i i := by
    have h := S.old_hand i (chartAt Ang i x) hi.2
    rw [(chartAt Ang i).left_inv hi.1] at h
    exact h
  have hand_j : S.hand j x=S.hand j j := by
    have h := S.old_hand j (chartAt Ang j x) hj.2
    rw [(chartAt Ang j).left_inv hj.1] at h
    exact h
  have correct : 0<S.hand i i*(actualNativeAngularTwoColumnDet D*S.hand j j) := by
    rw [←hand_i,←hand_j]
    exact S.hand_difference j i x hj.1 hi.1
  have hands : 0<actualNativeAngularPairDet a b*actualNativeAngularPairDet (D u) (D v) :=
    the_original_two_hands_and_the_real_positive_change_preserve_the_orientation_of_the_two_actual_angular_pairs
      D a b u v (S.hand i i) (S.hand j j) (S.hand_unit i i) (S.hand_unit j j) oi oj correct
  obtain ⟨one,ua,va,all⟩ :=
    the_same_two_oriented_orthonormal_angular_pairs_read_their_actual_unit_comparison_by_the_original_metric_and_preserve_every_real_angle
      g a b (D u) (D v) a₁ b₁ o₁ o₂ u₁ v₁ ov hands
  refine ⟨one,ua,va,?_⟩
  intro θ hc hs t
  apply Subtype.ext
  rw [S.angleReads i ⟨x,hi⟩,S.angleReads j ⟨x,hj⟩]
  rw [←the_actual_angular_rechart_derivative_carries_the_identical_physical_tangent_inverse_from_one_true_room_to_the_other j i x hj.1 hi.1]
  apply congrArg (actualNativeAngularTangentInverse i x)
  change Real.cos (Real.pi*(θ+t)) • a+Real.sin (Real.pi*(θ+t)) • b =
    D (Real.cos (Real.pi*t) • u+Real.sin (Real.pi*t) • v)
  rw [map_add,map_smul,map_smul]
  exact all θ hc hs t

theorem measuredOverlapCoefficientsContinuous
    (cts : ∀ p u v,ContinuousOn (fun y=>K p y u v) (chartAt Ang p).target) (i j : X) :
    Continuous (fun x : ↥(S.U i∩S.U j)=>S.measuredOverlapCos i j x.val) ∧
    Continuous (fun x : ↥(S.U i∩S.U j)=>S.measuredOverlapSin i j x.val) := by
  let W := ↥(S.U i∩S.U j)
  let q (p : X) (x : W) := chartAt Ang p x.val
  have qi : Continuous (q i) :=
    (chartAt Ang i).continuousOn.comp_continuous continuous_subtype_val (fun x=>x.property.1.1)
  have qj : Continuous (q j) :=
    (chartAt Ang j).continuousOn.comp_continuous continuous_subtype_val (fun x=>x.property.2.1)
  have e₁ : Continuous (fun x : W=>S.a i (q i x)) :=
    (S.first_continuous i).comp_continuous qi (fun x=>x.property.1.2)
  have e₂ : Continuous (fun x : W=>S.b i (q i x)) :=
    (S.second_continuous i).comp_continuous qi (fun x=>x.property.1.2)
  have f₁ : Continuous (fun x : W=>S.a j (q j x)) :=
    (S.first_continuous j).comp_continuous qj (fun x=>x.property.2.2)
  let T := (chartAt Ang j).target ∩ (chartAt Ang j).symm ⁻¹' (chartAt Ang i).source
  have To : IsOpen T := (chartAt Ang j).symm.continuousOn.isOpen_inter_preimage
    (chartAt Ang j).open_target (chartAt Ang i).open_source
  have qT (x : W) : q j x∈T := by
    refine ⟨(chartAt Ang j).map_source x.property.2.1,?_⟩
    change (chartAt Ang j).symm (chartAt Ang j x.val)∈(chartAt Ang i).source
    rw [(chartAt Ang j).left_inv x.property.2.1]
    exact x.property.1.1
  have sm := the_actual_two_angular_charts_have_their_native_smooth_transition_on_the_whole_original_overlap j i
  have Dct : Continuous (fun x : W=>actualNativeAngularRechartDerivative j i x.val) :=
    (sm.continuousOn_fderiv_of_isOpen To (by simp : (1:ℕ∞ω)≤∞)).comp_continuous qj qT
  let a : C(W,Ang) := ⟨fun x=>S.physicalA i x.val,e₁⟩
  let b : C(W,Ang) := ⟨fun x=>S.physicalB i x.val,e₂⟩
  let al : C(W,Ang) := ⟨fun x=>actualNativeAngularRechartDerivative j i x.val (S.physicalA j x.val),Dct.clm_apply f₁⟩
  have cc (u v : Ang) : Continuous (fun x : W=>K i (q i x) u v) :=
    (cts i u v).comp_continuous qi (fun x=>(chartAt Ang i).map_source x.property.1.1)
  exact ⟨actual_native_two_dimensional_metric_pairing_is_jointly_continuous_in_both_true_moving_columns _ cc a al,
    actual_native_two_dimensional_metric_pairing_is_jointly_continuous_in_both_true_moving_columns _ cc b al⟩

theorem sameMeasuredStableOverlapCycle
    (read : ∀ p x,x∈(chartAt Ang p).source→∀ u v : Ang,
      γ x (mfderiv Jℝ Jℝ (chartAt Ang p).symm (chartAt Ang p x) u)
        (mfderiv Jℝ Jℝ (chartAt Ang p).symm (chartAt Ang p x) v)=K p (chartAt Ang p x) u v)
    (i j k x : X) (hi : x∈S.U i) (hj : x∈S.U j) (hk : x∈S.U k) :
    S.measuredStableOverlap i j x*S.measuredStableOverlap j k x=S.measuredStableOverlap i k x := by
  let dij := actualNativeAngularRechartDerivative j i x
  let djk := actualNativeAngularRechartDerivative k j x
  let dik := actualNativeAngularRechartDerivative k i x
  let a := S.physicalA i x
  let b := S.physicalB i x
  let v := S.physicalA k x
  let c₁ := S.measuredOverlapCos i j x
  let s₁ := S.measuredOverlapSin i j x
  let c₂ := S.measuredOverlapCos j k x
  let s₂ := S.measuredOverlapSin j k x
  let G := K i (chartAt Ang i x)
  have eq₁ : dij (S.physicalA j x)=c₁•a+s₁•b := (S.sameNativeMeasuredTwoFrameOverlap read i j x hi hj).2.1
  have eq₂ : dij (S.physicalB j x)=(-s₁)•a+c₁•b := (S.sameNativeMeasuredTwoFrameOverlap read i j x hi hj).2.2.1
  have eq₃ : djk v=c₂•S.physicalA j x+s₂•S.physicalB j x :=
    (S.sameNativeMeasuredTwoFrameOverlap read j k x hj hk).2.1
  have comp : dik=dij.comp djk :=
    actual_native_angular_derivatives_compose_on_the_same_true_triple_intersection k j i x hk.1 hj.1 hi.1
  have eq : dik v=(c₁*c₂-s₁*s₂)•a+(s₁*c₂+c₁*s₂)•b := by
    rw [comp,ContinuousLinearMap.comp_apply,eq₃,map_add,map_smul,map_smul,eq₁,eq₂]
    ext <;> simp <;> ring
  obtain ⟨a₁,b₁,o₁,o₂,_⟩ := S.frame i (chartAt Ang i x) hi.2
  have A₁ : G a a=1 := a₁
  have B₁ : G b b=1 := b₁
  have ort₁ : G a b=0 := o₁
  have ort₂ : G b a=0 := o₂
  have C : S.measuredOverlapCos i k x=c₁*c₂-s₁*s₂ := by
    change G a (dik v)=_
    rw [eq,map_add,map_smul,map_smul]
    simp only [A₁,ort₁,smul_eq_mul,mul_one,mul_zero,add_zero]
  have T : S.measuredOverlapSin i k x=s₁*c₂+c₁*s₂ := by
    change G b (dik v)=_
    rw [eq,map_add,map_smul,map_smul]
    simp only [ort₂,B₁,smul_eq_mul,mul_one,mul_zero,zero_add]
  change actualNativeStableAngleBlock c₁ s₁*actualNativeStableAngleBlock c₂ s₂ =
    actualNativeStableAngleBlock (S.measuredOverlapCos i k x) (S.measuredOverlapSin i k x)
  rw [the_two_physical_angle_block_comparisons_multiply_in_the_same_normal_direction,C,T]
end ActualNativeOrientedMeasuredAngularRooms

theorem the_same_actual_measured_angular_sphere_produces_a_continuous_unit_stable_spin_lift_of_its_original_metric_tangent_atlas
    [CompactSpace X] [T2Space X] [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
    (h : X≃ₜ actualTopologicalAngularStandardSphere) (origin : X)
    (γ : X→Ang→L[ℝ] Ang→L[ℝ]ℝ)
    (positive : ∀x (v : Ang),v≠0→0<γ x v v)
    (symmetric : ∀x (u v : Ang),γ x u v=γ x v u)
    (K : X→Ang→Ang→L[ℝ] Ang→L[ℝ]ℝ)
    (cts : ∀ p u v,ContinuousOn (fun y=>K p y u v) (chartAt Ang p).target)
    (read : ∀ p x,x∈(chartAt Ang p).source→∀u v : Ang,
      γ x (mfderiv Jℝ Jℝ (chartAt Ang p).symm (chartAt Ang p x) u)
        (mfderiv Jℝ Jℝ (chartAt Ang p).symm (chartAt Ang p x) v)=K p (chartAt Ang p x) u v) :
    ∃ S : ActualNativeOrientedMeasuredAngularRooms γ K,
      ∃ L : ∀i j,C(↥(S.U i∩S.U j),NativeSpinQuaternion),
        (∀i j x,nativeSpinQNorm (L i j x)=1 ∧ nativeSpinQMatrix (L i j x)=S.measuredStableOverlap i j x.val) ∧
        ∀ i j k x (hi : x∈S.U i) (hj : x∈S.U j) (hk : x∈S.U k),
          nativeSpinQProduct (L i j ⟨x,hi,hj⟩) (L j k ⟨x,hj,hk⟩)=L i k ⟨x,hi,hk⟩ := by
  obtain ⟨S⟩ := the_same_true_oriented_measured_angular_carrier_supplies_its_actual_covered_contractible_local_frame_and_angle_roster
    γ positive symmetric K cts read origin
  obtain ⟨_,_,_,_,_,_,_,_,_,_,R,_,_,_,SO,odd⟩ :=
    the_same_true_angular_carrier_with_its_own_measured_unit_tangent_directions_has_one_global_odd_rotation_from_its_original_opposite_marks
      h γ positive K cts read the_actual_two_angular_charts_have_their_native_smooth_transition_on_the_whole_original_overlap
  let C (i j : X) : C(↥(S.U i∩S.U j),ℝ) :=
    ⟨fun x=>S.measuredOverlapCos i j x.val,(S.measuredOverlapCoefficientsContinuous cts i j).1⟩
  let T (i j : X) : C(↥(S.U i∩S.U j),ℝ) :=
    ⟨fun x=>S.measuredOverlapSin i j x.val,(S.measuredOverlapCoefficientsContinuous cts i j).2⟩
  obtain ⟨L,lread,cyc⟩ :=
    the_same_actual_local_angular_frame_roster_has_one_continuous_unit_spin_cocycle_for_its_true_plane_rotations
      (actualMeasuredNativeAngularOpposite γ) R SO odd S.U S.trueRoomContractible S.trueRoomLocallyPathConnected
      S.origin S.angle S.angleHalf C T
      (fun i j x=>(S.sameNativeMeasuredTwoFrameOverlap read i j x.val x.property.1 x.property.2).1)
      (fun i j x=>(S.sameNativeMeasuredTwoFrameOverlap read i j x.val x.property.1 x.property.2).2.2.2)
      (fun i j k x hi hj hk=>S.sameMeasuredStableOverlapCycle read i j k x hi hj hk)
  exact ⟨S,L,lread,cyc⟩

#print axioms the_same_actual_measured_angular_sphere_produces_a_continuous_unit_stable_spin_lift_of_its_original_metric_tangent_atlas
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
