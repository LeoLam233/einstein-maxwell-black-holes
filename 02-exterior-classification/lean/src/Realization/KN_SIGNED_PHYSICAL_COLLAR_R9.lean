import TOD2_REALIZATION_KN_ORIGINAL_BL_OPTICAL_PRICE_R5

/-! C30R §9.1: signed coordinates on the actual KN collar.
The algebra is written with the original time and azimuth
increments; both signs have the same exterior overlap. -/
namespace EMClassification.KNConverse
noncomputable section
set_option autoImplicit false

def signedCollarSquare (P:Parameters) (ε r s dw dr dθ dφ:ℝ) : ℝ :=
  -(radialDelta P r)/(sigma P r s)*(dw-P.spin*s*dφ)^2+
    2*ε*(dw-P.spin*s*dφ)*dr+
    sigma P r s*dθ^2+
    s/(sigma P r s)*(radialA P r*dφ-P.spin*dw)^2

def signedCollarBilinear (P:Parameters) (ε r s:ℝ)
    (dw dr dθ dφ ew er eθ eφ:ℝ) : ℝ :=
  -(radialDelta P r)/(sigma P r s)*(dw-P.spin*s*dφ)*(ew-P.spin*s*eφ)+
    ε*((dw-P.spin*s*dφ)*er+(ew-P.spin*s*eφ)*dr)+
    sigma P r s*dθ*eθ+
    s/(sigma P r s)*(radialA P r*dφ-P.spin*dw)*(radialA P r*eφ-P.spin*ew)

theorem kn_actual_signed_BL_overlap
    (P:Parameters) (ε r s dw dr dθ dφ:ℝ) (sgn:ε^2=1)
    (hr:outer P<r) (hs:0≤s) (hs₁:s≤1) :
    blPhysicalSquare P r s
      (dw-ε*radialA P r/radialDelta P r*dr) dr dθ
      (dφ-ε*P.spin/radialDelta P r*dr)=signedCollarSquare P ε r s dw dr dθ dφ := by
  obtain ⟨r0,d0,sp,_,_⟩ := kn_original_bl_exterior_positivity_and_radial_cap P r s hr hs hs₁
  have s0 := (sq_pos_of_pos r0).trans_le sp
  have first : (dw-ε*radialA P r/radialDelta P r*dr)-
      P.spin*s*(dφ-ε*P.spin/radialDelta P r*dr)=dw-P.spin*s*dφ-ε*sigma P r s/radialDelta P r*dr := by
    unfold sigma
    ring
  have second : radialA P r*(dφ-ε*P.spin/radialDelta P r*dr)-
      P.spin*(dw-ε*radialA P r/radialDelta P r*dr)=radialA P r*dφ-P.spin*dw := by ring
  unfold blPhysicalSquare signedCollarSquare
  rw [first,second]
  let e : ℝ := dw-P.spin*s*dφ
  have base : -(radialDelta P r)/(sigma P r s)*(e-ε*sigma P r s/radialDelta P r*dr)^2+
      (sigma P r s/radialDelta P r)*dr^2=
      -(radialDelta P r)/(sigma P r s)*e^2+2*ε*e*dr+
        (1-ε^2)*sigma P r s/radialDelta P r*dr^2 := by
    field_simp [s0.ne',d0.ne']
    ring
  have b : -(radialDelta P r)/(sigma P r s)*(e-ε*sigma P r s/radialDelta P r*dr)^2+
      (sigma P r s/radialDelta P r)*dr^2= -(radialDelta P r)/(sigma P r s)*e^2+2*ε*e*dr := by
    simpa only [sgn,sub_self,zero_mul,zero_div,add_zero] using base
  dsimp only [e] at b
  linear_combination b

theorem kn_actual_signed_potential_changes_by_pure_radial_form
    (P:Parameters) (ε r s dw dr dφ:ℝ) (hs:0≤s) (hs₁:s≤1) (hr:outer P<r) :
    (-P.charge*r/sigma P r s)*
      ((dw-ε*radialA P r/radialDelta P r*dr)-
        P.spin*s*(dφ-ε*P.spin/radialDelta P r*dr))=
    (-P.charge*r/sigma P r s)*(dw-P.spin*s*dφ)+ε*P.charge*r/radialDelta P r*dr := by
  obtain ⟨r0,d0,sp,_,_⟩ := kn_original_bl_exterior_positivity_and_radial_cap P r s hr hs hs₁
  have s0 := (sq_pos_of_pos r0).trans_le sp
  field_simp [s0.ne',d0.ne']
  unfold sigma
  ring

theorem kn_actual_smooth_axis_square_invariant
    (P:Parameters) (r s dw dr dθ dφ:ℝ) (ε:ℝ) :
    signedCollarSquare P ε r s dw dr dθ dφ=
      -(radialDelta P r)/(sigma P r s)*(dw-P.spin*s*dφ)^2+
      2*ε*(dw-P.spin*s*dφ)*dr+
      sigma P r s*(dθ^2+s*dφ^2)+
      ((P.spin^2)*(radialA P r+sigma P r s)/(sigma P r s))*(s*dφ)^2-
      (2*radialA P r*P.spin/(sigma P r s))*dw*(s*dφ)+
      P.spin^2*s/(sigma P r s)*dw^2 := by
  by_cases h : sigma P r s=0
  · unfold signedCollarSquare
    rw [h]
    simp
  · unfold signedCollarSquare
    field_simp [h]
    unfold sigma
    ring

theorem kn_actual_signed_Z_norm_and_root_normal
    (P:Parameters) (ε r s:ℝ) (_hs:0≤s) (hs₁:s≤1) (rr:P.M≤r) :
    signedCollarSquare P ε r s 1 0 0 (P.spin/radialA P r)=
      -(radialDelta P r)*(sigma P r s)/(radialA P r)^2 ∧
    (radialDelta P r=0→ε^2=1→∀dw dr dθ dφ,
      (ε*radialA P r/sigma P r s)*
        signedCollarBilinear P ε r s 1 0 0 (P.spin/radialA P r) dw dr dθ dφ=dr) := by
  have rp : 0<r := P.mass_pos.trans_le rr
  have p0 : 0<radialA P r := by unfold radialA;positivity
  have s0 : 0<sigma P r s := by
    unfold sigma radialA
    have h : 0≤P.spin^2*(1-s) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hs₁)
    nlinarith only [h,sq_pos_of_pos rp]
  refine ⟨?_,?_⟩
  · unfold signedCollarSquare
    field_simp [p0.ne',s0.ne']
    unfold sigma
    ring
  · intro d0 e dw dr dθ dφ
    have a : 1-P.spin*s*(P.spin/radialA P r)=sigma P r s/radialA P r := by unfold sigma;field_simp [p0.ne']
    have b : radialA P r*(P.spin/radialA P r)-P.spin*1=0 := by field_simp [p0.ne'];ring
    unfold signedCollarBilinear
    rw [d0,a,b]
    simp only [neg_zero,zero_div,zero_mul,mul_zero,add_zero,zero_add]
    calc
      _=ε^2*dr := by field_simp [p0.ne',s0.ne']
      _=dr := by rw [e,one_mul]

theorem kn_actual_signed_crossing_is_strictly_timelike
    (P:Parameters) (ε r s:ℝ) (e:ε^2=1) (hr:outer P<r) (hs:0≤s) (hs₁:s≤1) :
    signedCollarSquare P ε r s 1 (-ε) 0 (P.spin/radialA P r)<0 := by
  obtain ⟨r0,d0,sp,_,_⟩ := kn_original_bl_exterior_positivity_and_radial_cap P r s hr hs hs₁
  have s0 : 0<sigma P r s := (sq_pos_of_pos r0).trans_le sp
  have p0 : 0<radialA P r := by unfold radialA;positivity
  have eq : signedCollarSquare P ε r s 1 (-ε) 0 (P.spin/radialA P r)=
      -(radialDelta P r)*(sigma P r s)/(radialA P r)^2-2*sigma P r s/radialA P r := by
    have a : 1-P.spin*s*(P.spin/radialA P r)=sigma P r s/radialA P r := by unfold sigma;field_simp [p0.ne']
    have b : radialA P r*(P.spin/radialA P r)-P.spin*1=0 := by field_simp [p0.ne'];ring
    unfold signedCollarSquare
    rw [a,b]
    simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero]
    have c : 2*ε*(sigma P r s/radialA P r)*(-ε)= -2*(sigma P r s/radialA P r)*ε^2 := by ring
    rw [c,e,mul_one]
    field_simp [p0.ne',s0.ne']
    ring
  rw [eq]
  have neg : -(radialDelta P r)*sigma P r s/(radialA P r)^2<0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr d0) s0) (sq_pos_of_pos p0)
  exact sub_neg.mpr (neg.trans_le (by positivity))

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_signed_BL_overlap
#print axioms EMClassification.KNConverse.kn_actual_signed_potential_changes_by_pure_radial_form
#print axioms EMClassification.KNConverse.kn_actual_smooth_axis_square_invariant
#print axioms EMClassification.KNConverse.kn_actual_signed_Z_norm_and_root_normal
#print axioms EMClassification.KNConverse.kn_actual_signed_crossing_is_strictly_timelike
