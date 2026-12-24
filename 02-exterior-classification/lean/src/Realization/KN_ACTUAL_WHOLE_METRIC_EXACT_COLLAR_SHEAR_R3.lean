import TOD2_REALIZATION_KN_ACTUAL_DYONIC_PENCIL_TRUE_COLLAR_SHIFT_R4

/-! The physical BL and signed collar metrics agree on the actual
radial shear, including both poles. This is the same shear on which
the independently signed physical Faraday pencil has already been read. -/
namespace EMClassification.KNConverse
open Set Function
noncomputable section
set_option autoImplicit false
local notation "L" => KNModelVelocity

theorem kn_native_angular_bilinear_nulls_the_genuine_principal_shear_axis
    (a r:ℝ) (n:Fin 3→ℝ) (v:L) (N:actualSphereSquare n=1)
    (S0:wholeSphereSigma (r^2+a^2) a n≠0) :
    let U:=knNativeSameRadialShearDirection a r n
    knActualWholeSphereAngularBilinear (r^2+a^2) a n U v=0∧
    knActualWholeSphereAngularBilinear (r^2+a^2) a n v U=0 := by
  intro U
  let A:=r^2+a^2
  let S:=wholeSphereSigma A a n
  have s : 1-(n 2)^2=n 0^2+n 1^2 := by unfold actualSphereSquare at N;linarith only [N]
  have Eq : S=A-a^2*(n 0^2+n 1^2) := by unfold S wholeSphereSigma;rw [s]
  have NZ:S≠0:=S0
  constructor <;>
    simp [knActualWholeSphereAngularBilinear,knActualVelocityAzimuth,knActualVelocitySphere,
      knActualVelocityTime,U,knNativeSameRadialShearDirection,actualAxisTangent,smul_eq_mul] <;>
    simp only [←show A=r^2+a^2 from rfl,←show S=wholeSphereSigma A a n from rfl,s] <;>
    field_simp [NZ] <;>
    rw [Eq] <;>
    ring

theorem kn_actual_whole_sphere_metric_exact_BL_signed_overlap_after_true_radial_shear
    (a r Δ ε:ℝ) (n:Fin 3→ℝ) (u v:L) (N:actualSphereSquare n=1)
    (S0:wholeSphereSigma (r^2+a^2) a n≠0) (D0:Δ≠0) (ε2:ε^2=1) :
    let A:=r^2+a^2
    let U:=knNativeSameRadialShearDirection a r n
    let R:=fun w:L=>w+((-ε/Δ)*w.1.2) • U
    knActualWholeSphereExteriorBilinear A a Δ n (R u) (R v)=
      knActualWholeSphereSignedBilinear A a Δ ε n u v := by
  intro A U R
  let S:=wholeSphereSigma A a n
  have SZ:S≠0:=S0
  have rU : knActualVelocityRadius U=0 := rfl
  have E : knActualVelocityEta a n U=S := by
    have p:knActualVelocityEta a n U=knNativeSigma a r (n 2) :=
      (kn_native_principal_shift_reads_true_spherical_rows a r n 0 N (by simp [knNativeSphereTangency])).1
    rw [p]
    unfold S A wholeSphereSigma knNativeSigma
    ring
  have Rr (w:L) : knActualVelocityRadius (R w)=knActualVelocityRadius w := by
    simp only [R,map_add,map_smul,smul_eq_mul,rU,mul_zero,add_zero]
  have Re (w:L) : knActualVelocityEta a n (R w)=knActualVelocityEta a n w+
      (-ε/Δ)*(knActualVelocityRadius w)*S := by
    simp only [R,map_add,map_smul,smul_eq_mul,E]
    rfl
  have core (w:L) : knActualWholeSphereAngularBilinear A a n U w=0∧
      knActualWholeSphereAngularBilinear A a n w U=0 :=
    kn_native_angular_bilinear_nulls_the_genuine_principal_shear_axis a r n w N S0
  have angular : knActualWholeSphereAngularBilinear A a n (R u) (R v)=
      knActualWholeSphereAngularBilinear A a n u v := by
    simp only [R,map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
      (core u).2,(core v).1,(core U).1,mul_zero,add_zero]
  simp only [knActualWholeSphereExteriorBilinear,knActualWholeSphereSignedBilinear,
    _root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul,
    Rr,Re,angular]
  change (-Δ)/S*((knActualVelocityEta a n u+(-ε/Δ)*knActualVelocityRadius u*S)*
    (knActualVelocityEta a n v+(-ε/Δ)*knActualVelocityRadius v*S))+
    S/Δ*(knActualVelocityRadius u*knActualVelocityRadius v)+
    knActualWholeSphereAngularBilinear A a n u v=
    (-Δ)/S*(knActualVelocityEta a n u*knActualVelocityEta a n v)+
    ε*(knActualVelocityEta a n u*knActualVelocityRadius v+
      knActualVelocityRadius u*knActualVelocityEta a n v)+knActualWholeSphereAngularBilinear A a n u v
  field_simp [SZ,D0]
  ring_nf
  simp only [ε2]
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_native_angular_bilinear_nulls_the_genuine_principal_shear_axis
#print axioms EMClassification.KNConverse.kn_actual_whole_sphere_metric_exact_BL_signed_overlap_after_true_radial_shear
