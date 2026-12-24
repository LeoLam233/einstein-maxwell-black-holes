import TOD2_REALIZATION_KN_ACTUAL_Q_NATIVE_METRIC_SLOT_IDENTITY_R3

/-! The source's real charge pencil in the actual fixed q-room
is exactly the physical Faraday of the native sphere chart, in
all ordered tangent axes and at both signed root choices. -/
namespace EMClassification.KNConverse
open Set Function Matrix
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
local notation "V" => KNModelVelocity

theorem kn_native_Q_both_charge_pencils_read_exact_from_sphere_tangent
    (a r q φ dt dr dq dp et er eq ep:ℝ) (Q:q∈Ioo (-1:ℝ) 1) (r0:0<r) :
    let n:=knActualPositiveLatSphere q φ
    let u:V:=((dt,dr),knActualPositiveLatVelocity q φ dq dp)
    let v:V:=((et,er),knActualPositiveLatVelocity q φ eq ep)
    let A:=r^2+a^2
    let σ:=knNativeSigma a r (-q)
    let ζ:=dr*(et-a*(1-q^2)*ep)-er*(dt-a*(1-q^2)*dp)
    let ξ:=dq*(A*ep-a*et)-eq*(A*dp-a*dt)
    knNativeElectricPencil a r n u v=((r^2-a^2*q^2)*ζ+2*a*r*(-q)*ξ)/σ^2 ∧
    knNativeMagneticPencil a r n u v=((-2*a*r*(-q))*ζ+(r^2-a^2*q^2)*ξ)/σ^2 := by
  intro n u v A σ ζ ξ
  let R:=knActualPositiveLatRadius q
  let θ:=Real.arccos (-q)
  obtain ⟨C,S,N,U⟩:=kn_actual_positive_latitude_has_southward_coordinate_and_true_polar_read q φ dq dp Q
  have V₀ := (kn_actual_positive_latitude_has_southward_coordinate_and_true_polar_read q φ eq ep Q).2.2.2
  have p : knNativeSigma a r (Real.cos θ)≠0 := by
    unfold knNativeSigma
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos r0) (mul_nonneg (sq_nonneg _) (sq_nonneg _))).ne'
  have p0 : R≠0:=(kn_original_positive_latitude_radius_and_unit q φ Q).1.ne'
  have p2 : R^2=1-q^2:=(kn_original_positive_latitude_radius_and_unit q φ Q).2.1
  have X : Real.sin θ*(dq/R*(A*ep-a*et)-eq/R*(A*dp-a*dt))=ξ := by
    rw [S]
    change R*(dq/R*(A*ep-a*et)-eq/R*(A*dp-a*dt))=_
    field_simp [p0]
    unfold ξ
    ring
  have H:=kn_native_original_both_pencils_exact_polar_reads a r θ φ dt dr (dq/R) dp et er (eq/R) ep p
  change knNativeElectricPencil a r (originalSpherePoint θ φ)
      ((dt,dr),originalSphereVelocity θ φ (dq/R) dp) ((et,er),originalSphereVelocity θ φ (eq/R) ep)=_ ∧
    knNativeMagneticPencil a r (originalSpherePoint θ φ)
      ((dt,dr),originalSphereVelocity θ φ (dq/R) dp) ((et,er),originalSphereVelocity θ φ (eq/R) ep)=_ at H
  change knNativeElectricPencil a r _ ((dt,dr),knActualPositiveLatVelocity q φ dq dp)
        ((et,er),knActualPositiveLatVelocity q φ eq ep)=_ ∧
    knNativeMagneticPencil a r _ ((dt,dr),knActualPositiveLatVelocity q φ dq dp)
      ((et,er),knActualPositiveLatVelocity q φ eq ep)=_
  rw [show n=originalSpherePoint θ φ from N,U,V₀]
  have C₁ : Real.cos θ= -q:=C
  have S₁ : Real.sin θ=R:=S
  have P₁ : (Real.sin θ)^2=1-q^2:=(congrArg (fun w:ℝ=>w^2) S₁).trans p2
  rw [P₁,X,C₁,neg_sq] at H
  exact H

theorem kn_native_Q_whole_signed_Faraday_matches_true_written_pencil_axes
    (P:Parameters) (ε Qe Qm ρ:ℝ) (C:P.charge=physicalTotalKNCharge Qe Qm)
    (eps:ε^2=1) (ρ0:0<ρ) (ρp:ρ<outer P)
    (x:SpaceTimeModel) (hx:x∈knActualSignedQCollarOpen P ρ)
    (Q:axisRead 2 x∈Ioo (-1:ℝ) 1) (i j:Ix4) :
    let r:=axisRead 1 x
    let q:=axisRead 2 x
    let φ:=axisRead 3 x
    let K:=fun (w:SpaceTimeModel)=>((axisRead 0 w,axisRead 1 w),
      knActualPositiveLatVelocity q φ (axisRead 2 w) (axisRead 3 w))
    knNativeDyonicPencil P.spin r Qe Qm (knActualPositiveLatSphere q φ) (K (eAxis i)) (K (eAxis j))=
      knActualSignedQDyonic P ε Qe Qm x i j := by
  intro r q φ K
  have r0 : 0<r := by linarith only [hx.1.1,ρp]
  have Y := kn_actual_explicit_Q_pencil_equals_original_signed_charge_through_the_same_root
    P ε Qe Qm ρ C eps ρ0 ρp x hx
  rw [←Y]
  let J:=fun (k l:Ix4)=>axisRead k (eAxis l)
  have D (k l:Ix4) : J k l=knActualQOne k l := by simp [J,axisRead,eAxis,knActualQOne,eq_comm]
  have ⟨E,M⟩:=kn_native_Q_both_charge_pencils_read_exact_from_sphere_tangent P.spin r q φ
    (J 0 i) (J 1 i) (J 2 i) (J 3 i) (J 0 j) (J 1 j) (J 2 j) (J 3 j) Q r0
  unfold knNativeDyonicPencil
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  change Qe*knNativeElectricPencil P.spin r _ _ _+Qm*knNativeMagneticPencil P.spin r _ _ _=
    knActualExplicitQFaraday P.spin Qe Qm x i j
  rw [E,M]
  simp [D,knActualExplicitQFaraday,knActualQWedge,knActualQEta,knActualQXi,r,q]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_native_Q_both_charge_pencils_read_exact_from_sphere_tangent
#print axioms EMClassification.KNConverse.kn_native_Q_whole_signed_Faraday_matches_true_written_pencil_axes
