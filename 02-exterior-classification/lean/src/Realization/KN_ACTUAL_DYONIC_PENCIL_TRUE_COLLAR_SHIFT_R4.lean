import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_DYONIC_PENCIL_R3

/-! The truly regular native electric/magnetic rows transform together
under the exact Boyer–Lindquist to ingoing/outgoing radial shear.
No angle coordinate is used, and the result holds at both poles. -/
namespace EMClassification.KNConverse
open Set Function
noncomputable section
set_option autoImplicit false
local notation "E" => KNModelVelocity

def knNativeSphereTangency (n:Fin 3→ℝ) (u:E) : Prop :=
  n 0*u.2 0+n 1*u.2 1+n 2*u.2 2=0

def knNativeSameRadialShearDirection (a r:ℝ) (n:Fin 3→ℝ) : E :=
  ((r^2+a^2,0),fun i=>a*actualAxisTangent n i)

theorem kn_native_principal_shift_reads_true_spherical_rows
    (a r:ℝ) (n:Fin 3→ℝ) (v:E) (N:actualSphereSquare n=1) (T:knNativeSphereTangency n v) :
    let U:=knNativeSameRadialShearDirection a r n
    knActualVelocityEta a n U=knNativeSigma a r (n 2)∧
    knActualVelocityRadius U=0∧knActualVelocitySphere 2 U=0∧
    knNativeWedge (knActualVelocitySphere 0) (knActualVelocitySphere 1) U v=a*n 2*v.2 2∧
    knNativeSphereArea n U v=a*v.2 2 := by
  intro U
  have Eη : knActualVelocityEta a n U=knNativeSigma a r (n 2) := by
    simp [U,knNativeSameRadialShearDirection,knActualVelocityEta,knActualVelocityTime,
      knActualVelocityAzimuth,knActualVelocitySphere,actualAxisTangent,knNativeSigma,smul_eq_mul]
    unfold actualSphereSquare at N
    linear_combination -(a^2)*N
  have ET : n 0*v.2 0+n 1*v.2 1+n 2*v.2 2=0 := T
  have E₁ : knNativeWedge (knActualVelocitySphere 0) (knActualVelocitySphere 1) U v=a*n 2*v.2 2 := by
    simp [U,knNativeSameRadialShearDirection,kn_same_native_wedge_true_evaluation,
      knActualVelocitySphere,actualAxisTangent]
    linear_combination -a*ET
  have E₂ : knNativeSphereArea n U v=a*v.2 2 := by
    calc
      _=a*((n 0^2+n 1^2+n 2^2)*v.2 2 - n 2*(n 0*v.2 0+n 1*v.2 1+n 2*v.2 2)) := by
        simp [knNativeSphereArea,U,knNativeSameRadialShearDirection,kn_same_native_wedge_true_evaluation,
          knActualVelocitySphere,actualAxisTangent,smul_eq_mul]
        ring
      _=_ := by
        unfold actualSphereSquare at N
        rw [N,ET,one_mul,mul_zero,sub_zero]
  exact ⟨Eη,rfl,by simp [U,knNativeSameRadialShearDirection,knActualVelocitySphere,actualAxisTangent],E₁,E₂⟩

theorem kn_actual_native_electric_and_magnetic_shear_contractions_are_pure_radial
    (a r:ℝ) (n:Fin 3→ℝ) (v:E) (N:actualSphereSquare n=1) (T:knNativeSphereTangency n v)
    (S0:knNativeSigma a r (n 2)≠0) :
    let U:=knNativeSameRadialShearDirection a r n
    let x:=n 2
    let S:=knNativeSigma a r x
    knNativeElectricPencil a r n U v= (-(r^2-a^2*x^2)/S)*v.1.2∧
    knNativeMagneticPencil a r n U v=(2*a*x*r/S)*v.1.2 := by
  intro U x S
  have ⟨η,r0,x0,w,area⟩:=kn_native_principal_shift_reads_true_spherical_rows a r n v N T
  change knActualVelocityEta a n U=S at η
  change knActualVelocityRadius U=0 at r0
  change knActualVelocitySphere 2 U=0 at x0
  change knNativeWedge (knActualVelocitySphere 0) (knActualVelocitySphere 1) U v=a*x*v.2 2 at w
  change knNativeSphereArea n U v=a*v.2 2 at area
  have dr : knActualVelocityRadius v=v.1.2 := rfl
  have dx : knActualVelocitySphere 2 v=v.2 2 := rfl
  constructor <;>
    simp only [knNativeElectricPencil,knNativeMagneticPencil,knNativeEtaExteriorDerivative,
      add_apply,smul_apply,smul_eq_mul,w,area] <;>
    simp only [kn_same_native_wedge_true_evaluation,knNativeElectricWeightDerivative,
      knNativeMagneticWeightDerivative,add_apply,smul_apply,smul_eq_mul,η,r0,x0,dr,dx,mul_zero,zero_add,zero_mul,zero_sub] <;>
    dsimp only [S,x] <;>
    field_simp [S0] <;>
    (try simp only [knNativeSigma]) <;>
    ring

private theorem kn_native_alternating_radial_row_cancels_exact_shear
    (F:E→L[ℝ]E→L[ℝ]ℝ) (alt:∀u,F u u=0) (U u v:E) (d b:ℝ)
    (hu:F U u=b*u.1.2) (hv:F U v=b*v.1.2) :
    F (u+(d*u.1.2) • U) (v+(d*v.1.2) • U)=F u v := by
  have skew : F u U= -F U u := by
    have H:=alt (u+U)
    simp only [map_add,add_apply,alt,zero_add,add_zero] at H
    linarith only [H]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,skew,alt,hu,hv,mul_zero,add_zero]
  ring

theorem kn_native_both_dyonic_fields_invariant_under_actual_collar_velocity_change
    (a r q m d:ℝ) (n:Fin 3→ℝ) (u v:E) (N:actualSphereSquare n=1)
    (Tu:knNativeSphereTangency n u) (Tv:knNativeSphereTangency n v)
    (S0:knNativeSigma a r (n 2)≠0) :
    let U:=knNativeSameRadialShearDirection a r n
    knNativeDyonicPencil a r q m n (u+(d*u.1.2) • U) (v+(d*v.1.2) • U)=
      knNativeDyonicPencil a r q m n u v := by
  intro U
  obtain ⟨Au,Bu⟩:=kn_actual_native_electric_and_magnetic_shear_contractions_are_pure_radial a r n u N Tu S0
  obtain ⟨Av,Bv⟩:=kn_actual_native_electric_and_magnetic_shear_contractions_are_pure_radial a r n v N Tv S0
  have alt z:=kn_native_real_electric_and_magnetic_pencil_is_alternating a r q m n z
  have X := kn_native_alternating_radial_row_cancels_exact_shear (knNativeElectricPencil a r n)
    (fun z=>(alt z).1) U u v d _ Au Av
  have Y := kn_native_alternating_radial_row_cancels_exact_shear (knNativeMagneticPencil a r n)
    (fun z=>(alt z).2.1) U u v d _ Bu Bv
  simp only [knNativeDyonicPencil,add_apply,smul_apply,smul_eq_mul,X,Y]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_native_principal_shift_reads_true_spherical_rows
#print axioms EMClassification.KNConverse.kn_actual_native_electric_and_magnetic_shear_contractions_are_pure_radial
#print axioms EMClassification.KNConverse.kn_native_both_dyonic_fields_invariant_under_actual_collar_velocity_change
