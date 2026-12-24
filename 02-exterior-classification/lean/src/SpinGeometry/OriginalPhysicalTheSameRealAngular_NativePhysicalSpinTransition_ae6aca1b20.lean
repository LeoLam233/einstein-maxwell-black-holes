import C30RSeatSpin.OriginalPhysicalTheTrueUnitPlanePhaseHasLocalRealReadingsAndItsExactNativeHalfAngleSpinRotationR2

/-! Read one actual overlap in its own continuous plane coefficients.
Although its real argument need not be globally continuous, the chosen
physical half-angle quaternion is: local real readings give the same
answer modulo the exact doubled return. This continuity is not obtained
by assuming that the full overlap is connected. -/
namespace EMClassification.Tod3.SpinClifford
open Set Function Filter Topology PairedGeometry
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false

theorem the_same_two_actual_angular_quaternion_gauges_select_one_continuous_physical_spin_comparison_on_their_entire_overlap
    {X : Type*} [TopologicalSpace X] (c s : C(X,ℝ))
    (unit : ∀x,c x^2+s x^2=1)
    (A B : C(X×ℝ,SpinRealMatrix)) (P Q : C(X×ℝ,NativeSpinQuaternion))
    (SO : ∀t,(B t).transpose*B t=1 ∧ (B t).det=1)
    (pa : ∀t,nativeSpinQNorm (P t)=1 ∧ nativeSpinQMatrix (P t)=A t)
    (qb : ∀t,nativeSpinQNorm (Q t)=1 ∧ nativeSpinQMatrix (Q t)=B t)
    (odd : ∀x t,P (x,t+2)= -P (x,t))
    (shift : ∀ x u,Real.cos (Real.pi*u)=c x→Real.sin (Real.pi*u)=s x→∀t,A (x,u+t)=B (x,t)) :
    ∃ (r : X→ℝ) (L : C(X,NativeSpinQuaternion)),
      (∀ x,Real.cos (Real.pi*r x)=c x ∧ Real.sin (Real.pi*r x)=s x ∧
        ∀t,P (x,r x+t)=Q (x,t)) ∧
      ∀x,L x=actualNativeStableHalfAngle (r x) ∧ nativeSpinQNorm (L x)=1 ∧
        nativeSpinQMatrix (L x)=actualNativeStableAngleBlock (c x) (s x) := by
  classical
  have lift (x : X) (u : ℝ) (cu : Real.cos (Real.pi*u)=c x) (su : Real.sin (Real.pi*u)=s x) :
      let r := if P (x,u)=Q (x,0) then u else u+2
      (r=u ∨ r=u+2) ∧ ∀t,P (x,r+t)=Q (x,t) := by
    let i : C(ℝ,X×ℝ) := ⟨fun t=>(x,t),continuous_const.prodMk continuous_id⟩
    exact the_two_true_angular_quaternion_readers_share_the_whole_line_after_the_unique_physical_phase_choice_modulo_the_double_period
      (A.comp i) (B.comp i) (P.comp i) (Q.comp i) (fun t=>SO (x,t)) (fun t=>pa (x,t))
      (fun t=>qb (x,t)) (odd x) u (shift x u cu su)
  have same (x : X) (u r : ℝ) (choice : r=u ∨ r=u+2) (cu : Real.cos (Real.pi*u)=c x)
      (su : Real.sin (Real.pi*u)=s x) : Real.cos (Real.pi*r)=c x ∧ Real.sin (Real.pi*r)=s x := by
    rcases choice with h|h
    · rw [h]
      exact ⟨cu,su⟩
    · rw [h,show Real.pi*(u+2)=Real.pi*u+2*Real.pi by ring,Real.cos_add_two_pi,Real.sin_add_two_pi]
      exact ⟨cu,su⟩
  choose t tC tS using (fun x=>the_two_original_unit_plane_coefficients_have_one_real_angle_reading (c x) (s x) (unit x))
  let r (x : X) := if P (x,t x)=Q (x,0) then t x else t x+2
  have read (x : X) : Real.cos (Real.pi*r x)=c x ∧ Real.sin (Real.pi*r x)=s x ∧
      ∀u,P (x,r x+u)=Q (x,u) :=
    ⟨(same x (t x) (r x) (lift x (t x) (tC x) (tS x)).1 (tC x) (tS x)).1,
      (same x (t x) (r x) (lift x (t x) (tC x) (tS x)).1 (tC x) (tS x)).2,
      (lift x (t x) (tC x) (tS x)).2⟩
  let G (x : X) := actualNativeStableHalfAngle (r x)
  have GC : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨O,Oo,Ox,u,_,uRead⟩ :=
      the_same_actual_unit_plane_coefficients_have_a_continuous_local_real_phase_with_its_prescribed_start
        c s unit x (t x) (tC x) (tS x)
    let q₁ (y : X) := P (y,u y)
    let q₂ (y : X) := Q (y,0)
    let d (y : X) := actualNativeRelativeSpinSign (q₁ y) (q₂ y)
    have q₁c : Continuous q₁ := P.continuous.comp (continuous_id.prodMk u.continuous)
    have q₂c : Continuous q₂ := Q.continuous.comp (continuous_id.prodMk continuous_const)
    have qsame (y : X) (hy : y∈O) :
        nativeSpinQNorm (q₁ y)=1 ∧ nativeSpinQNorm (q₂ y)=1 ∧
          nativeSpinQMatrix (q₁ y)=nativeSpinQMatrix (q₂ y) := by
      refine ⟨(pa (y,u y)).1,(qb (y,0)).1,?_⟩
      change nativeSpinQMatrix (P (y,u y))=nativeSpinQMatrix (Q (y,0))
      rw [(pa _).2,(qb _).2]
      simpa only [add_zero] using shift y (u y) (uRead y hy).1 (uRead y hy).2 0
    have loc : d=ᶠ[𝓝 x] fun _=>d x := by
      apply actual_native_relative_spin_sign_locally_constant q₁ q₂ x
        (actual_quaternion_pair_continuous_at q₁ q₂ x q₁c.continuousAt q₂c.continuousAt)
      filter_upwards [Oo.eventually_mem Ox] with y hy
      exact qsame y hy
    let v (y : X) := u y + (if d x=0 then 0 else 2)
    have vc : Continuous v := u.continuous.add continuous_const
    have compC : Continuous (fun y=>actualNativeStableHalfAngle (v y)) :=
      actual_native_stable_half_angle_is_continuous.comp vc
    apply compC.continuousAt.congr_of_eventuallyEq
    filter_upwards [Oo.eventually_mem Ox,loc] with y hy hd
    have h : actualSpinLiftSign (d y) (q₂ y)=q₁ y :=
      (actual_native_relative_spin_sign_reads _ _ (qsame y hy).1 (qsame y hy).2.1 (qsame y hy).2.2).2
    have flag : v y=(if P (y,u y)=Q (y,0) then u y else u y+2) := by
      change d y=d x at hd
      by_cases z : d x=0
      · have sameQ : P (y,u y)=Q (y,0) := by
          simpa [q₁,q₂,hd,z,actualSpinLiftSign] using h.symm
        simp [v,z,sameQ]
      · have differentQ : P (y,u y)≠Q (y,0) := by
          intro e
          apply z
          rw [←hd]
          apply actual_spin_lift_sign_injective (q₂ y) (qsame y hy).2.1
          simpa [q₁,q₂,e,actualSpinLiftSign] using h
        simp [v,z,differentQ]
    have localMove := lift y (u y) (uRead y hy).1 (uRead y hy).2
    have run : (v y=u y ∨ v y=u y+2) ∧ ∀t,P (y,v y+t)=Q (y,t) := flag ▸ localMove
    have trig := same y (u y) (v y) run.1 (uRead y hy).1 (uRead y hy).2
    obtain ⟨k,hk⟩ := the_actual_cosine_and_sine_rows_of_one_physical_turn_determine_its_real_phase_modulo_exactly_one_full_turn
      (r y) (v y) ((read y).1.trans trig.1.symm) ((read y).2.1.trans trig.2.symm)
    have eq : P (y,r y)=P (y,v y) := by
      have a := (read y).2.2 0
      have b := run.2 0
      rw [add_zero] at a b
      exact a.trans b.symm
    obtain ⟨l,hl⟩ := the_same_physical_quaternion_return_distinguishes_even_from_odd_integral_angular_turns
      (fun t=>P (y,t)) (fun t=>(pa (y,t)).1) (odd y) _ _ k hk eq
    change actualNativeStableHalfAngle (r y)=actualNativeStableHalfAngle (v y)
    rw [hl,mul_comm (4:ℝ)]
    exact (actual_native_stable_half_angle_owns_its_exact_double_period.int_mul l) (v y)
  let L : C(X,NativeSpinQuaternion) := ⟨G,GC⟩
  refine ⟨r,L,read,fun x=>⟨rfl,(actual_native_stable_half_angle_reads_the_same_orientation_preserving_plane_rotation _).1,?_⟩⟩
  change nativeSpinQMatrix (actualNativeStableHalfAngle (r x))=_
  rw [(actual_native_stable_half_angle_reads_the_same_orientation_preserving_plane_rotation _).2,(read x).1,(read x).2.1]

#print axioms the_same_two_actual_angular_quaternion_gauges_select_one_continuous_physical_spin_comparison_on_their_entire_overlap
end
end EMClassification.Tod3.SpinClifford
