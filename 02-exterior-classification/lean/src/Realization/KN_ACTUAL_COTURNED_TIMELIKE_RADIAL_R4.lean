import TOD2_REALIZATION_KN_ACTUAL_AXIAL_COMPLETE_SQUARE_R3
import TOD2_REALIZATION_KN_OPPOSITE_SIGN_ACTUAL_TIME_PRIMITIVE_R2

/-! A single time speed pays both directions of a finite actual
radial annulus. The angular direction is the true axial tangent
of the same rotating unit sphere, including its fixed poles. -/
namespace EMClassification.KNConverse
open Set
noncomputable section
set_option autoImplicit false

theorem kn_actual_coturned_radial_vector_is_timelike
    (P:Parameters) (r dt dr:ℝ) (n:Fin 3→ℝ) (n1:actualSphereSquare n=1)
    (hr:outer P<r)
    (h:dr^2*azimuthB P r (actualAxisSquare n)<dt^2*(radialDelta P r)^2) :
    actualKNAmbientSphereSquare P r dt dr n
      (fun i=>(horizonShift P r (actualAxisSquare n)*dt)*actualAxisTangent n i)<0 := by
  let s := actualAxisSquare n
  let B := azimuthB P r s
  let D := radialDelta P r
  let S := sigma P r s
  let w := horizonShift P r s*dt
  have s0 : 0≤s := by unfold s actualAxisSquare;positivity
  have s1 : s≤1 := by unfold s actualAxisSquare;unfold actualSphereSquare at n1;nlinarith only [n1,sq_nonneg (n 2)]
  obtain ⟨r0,D0,S0,B0,_⟩ := kn_original_bl_exterior_positivity_and_radial_cap P r s hr s0 s1
  have Sp : 0<S := (sq_pos_of_pos r0).trans_le S0
  have Bp : 0<B := (pow_pos r0 4).trans_le B0
  have A : smoothAzimuthSphereForm n (fun i=>w*actualAxisTangent n i)=w*s := by
    unfold smoothAzimuthSphereForm actualAxisTangent s actualAxisSquare
    norm_num
    ring
  have T := kn_actual_axial_completed_without_pole_division P r dt dr n
    (fun i=>w*actualAxisTangent n i) n1 hr
  dsimp only at T
  change S*actualKNAmbientSphereSquare P r dt dr n _=
    -D*S^2/B*dt^2+S^2/D*dr^2+S^2*actualSphereSquare (fun i=>w*actualAxisTangent n i-w*actualAxisTangent n i)+
      actualAzimuthSurplus P r s*(smoothAzimuthSphereForm n (fun i=>w*actualAxisTangent n i)-w*s)^2 at T
  rw [A,sub_self] at T
  norm_num [actualSphereSquare] at T
  have E : -(D*S^2)/B*dt^2+S^2/D*dr^2=
    (S^2/(B*D))*(dr^2*B-dt^2*D^2) := by
    field_simp [Bp.ne',D0.ne']
    ring
  rw [E] at T
  have p : 0<S^2/(B*D) := div_pos (sq_pos_of_pos Sp) (mul_pos Bp D0)
  have m : (S^2/(B*D))*(dr^2*B-dt^2*D^2)<0 := mul_neg_of_pos_of_neg p (sub_neg.mpr h)
  have N : S*actualKNAmbientSphereSquare P r dt dr n (fun i=>w*actualAxisTangent n i)<0 := by
    rw [T]
    exact m
  apply lt_of_not_ge
  intro H
  exact (not_lt_of_ge (mul_nonneg Sp.le H)) N

theorem kn_actual_radial_annulus_has_uniform_two_way_clock
    (P:Parameters) (l u V:ℝ) (l0:outer P<l) (lu:l≤u) (V0:0≤V) :
    ∃C>0,∀ r∈Icc l u,∀n:Fin 3→ℝ,actualSphereSquare n=1→∀v:ℝ,|v|≤V→
      actualKNAmbientSphereSquare P r C v n
        (fun i=>(horizonShift P r (actualAxisSquare n)*C)*actualAxisTangent n i)<0 := by
  let L := l-outer P
  let H := radialA P u
  let C := 2*(V+1)*H/L^2
  have L0 : 0<L := sub_pos.mpr l0
  have u0 : 0<u := (P.mass_pos.trans_le (kn_original_root_exact_and_nonnegative P u).2.2).trans
    (l0.trans_le lu)
  have H0 : 0<H := by dsimp [H,radialA];positivity
  have C0 : 0<C := by dsimp [C];positivity
  refine ⟨C,C0,?_⟩
  intro r hr n nf v hv
  let s := actualAxisSquare n
  have s0 : 0≤s := by unfold s actualAxisSquare;positivity
  have s1 : s≤1 := by unfold s actualAxisSquare;unfold actualSphereSquare at nf;nlinarith only [nf,sq_nonneg (n 2)]
  have rx := l0.trans_le hr.1
  obtain ⟨R0,D0,_,B0,_⟩ := kn_original_bl_exterior_positivity_and_radial_cap P r s rx s0 s1
  have Ar : radialA P r≤H := by
    have h := pow_le_pow_left₀ R0.le hr.2 2
    dsimp [H,radialA]
    linarith only [h]
  have AR0 : 0≤radialA P r := by unfold radialA;positivity
  have Bc : azimuthB P r s≤H^2 := by
    have h : azimuthB P r s≤(radialA P r)^2 :=
      sub_le_self _ (mul_nonneg (mul_nonneg (sq_nonneg _) D0.le) s0)
    exact h.trans (pow_le_pow_left₀ AR0 Ar 2)
  have inner := kn_actual_outer_ge_inner P
  have DL : L^2≤radialDelta P r := by
    rw [(kn_original_root_exact_and_nonnegative P r).1,pow_two]
    exact mul_le_mul (sub_le_sub_right hr.1 _) (by dsimp [L];linarith only [hr.1,inner])
      L0.le (sub_nonneg.mpr rx.le)
  have V₂ : v^2≤V^2 := by
    rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hv 2
  have vc : v^2*azimuthB P r s≤(V*H)^2 := by
    rw [mul_pow]
    exact mul_le_mul V₂ Bc ((pow_nonneg R0.le 4).trans B0) (sq_nonneg _)
  have G : C*L^2=2*(V+1)*H := by dsimp [C];field_simp [L0.ne']
  have half : V*H<C*radialDelta P r := calc
    _<2*(V+1)*H := mul_lt_mul_of_pos_right (by linarith only [V0]) H0
    _=C*L^2 := G.symm
    _≤_ := mul_le_mul_of_nonneg_left DL C0.le
  have sq : (V*H)^2<(C*radialDelta P r)^2 := by
    exact pow_lt_pow_left₀ half (mul_nonneg V0 H0.le) (by decide : 2≠0)
  apply kn_actual_coturned_radial_vector_is_timelike P r C v n nf rx
  exact vc.trans_lt (by simpa only [mul_pow] using sq)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_coturned_radial_vector_is_timelike
#print axioms EMClassification.KNConverse.kn_actual_radial_annulus_has_uniform_two_way_clock