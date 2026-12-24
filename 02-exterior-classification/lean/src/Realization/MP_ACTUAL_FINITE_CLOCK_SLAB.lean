import TOD2_REALIZATION_MP_ACTUAL_TRUE_CLOCK_DERIVATIVE_BUDGET_R4

/-! Fixed physical-time slabs stay in one compact part of the actual
multi-centre exterior, including when the input arc uses another
parameter. The constant uses the real lower MP harmonic bound. -/
namespace EMClassification
open Set Filter Function
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem norm_MP_real_causal_clock_speed_without_reparametrization
    {k:ℕ} (P:MPCenters k) (γ:ℝ→Spatial) (a τ s:ℝ) (v:Spatial)
    (X:∀j,γ a≠P.center j)
    (C:P.metric (τ,⟨γ a,X⟩) (s,v) (s,v)≤0)
    (F:P.metric (τ,⟨γ a,X⟩) (s,v) (1,0)<0) :
    0<s ∧ ‖v‖≤s ∧ ∀i:Fin k,
      |-(spatialDot (γ a-P.center i) v/(mpActualAmbientRadius (P.center i) (γ a))^3)|≤
        (1/(P.mass i)^2)*s := by
  let q:ℝ×P.Exterior:=(τ,⟨γ a,X⟩)
  have OP := norm_mp_static_optical_speed P q (s,v) C F
  have H1 := (norm_mp_actual_harmonic_margin P q.2).1
  have E0 : 0≤normMPEuclidean v := Real.sqrt_nonneg _
  have LE : normMPEuclidean v≤s := by
    have E := pow_le_pow_left₀ zero_le_one H1 2
    simpa only [one_pow,one_mul] using
      (mul_le_mul_of_nonneg_right E E0).trans OP.2
  refine ⟨OP.1,(norm_mp_physical_coordinate_sup_le_Euclidean v).trans LE,?_⟩
  intro i
  let r:=mpActualAmbientRadius (P.center i) (γ a)
  have r0 : 0<r := (norm_MP_actual_ambient_radius_smooth_away (P.center i) (γ a) (X i)).2
  rw [abs_neg,abs_div,abs_of_nonneg (by positivity : 0≤r^3)]
  have small := norm_mp_physical_dot_abs_Cauchy (γ a-P.center i) v
  change |spatialDot (γ a-P.center i) v|≤r*normMPEuclidean v at small
  calc
    _≤r*normMPEuclidean v/r^3 := div_le_div_of_nonneg_right small (pow_nonneg r0.le _)
    _=normMPEuclidean v/r^2 := by field_simp [r0.ne']
    _≤s/(P.mass i)^2 := norm_mp_center_inverse_speed_price P q (s,v) C F i
    _=_ := by ring

theorem norm_MP_original_clock_slab_away_from_every_center
    {k:ℕ} (P:MPCenters k) (γ v:ℝ→Spatial) (T t:ℝ→ℝ) (a b:ℝ)
    (G:ContinuousOn γ (Icc a b)) (S:ContinuousOn T (Icc a b))
    (GD:∀x∈Ioo a b,HasDerivAt γ (v x) x)
    (TD:∀x∈Ioo a b,HasDerivAt T (t x) x)
    (X:∀x∈Icc a b,∀i:Fin k,γ x≠P.center i)
    (C:∀x,∀hx:x∈Ioo a b,
      P.metric (T x,⟨γ x,X x ⟨hx.1.le,hx.2.le⟩⟩) (t x,v x) (t x,v x)≤0)
    (F:∀x,∀hx:x∈Ioo a b,
      P.metric (T x,⟨γ x,X x ⟨hx.1.le,hx.2.le⟩⟩) (t x,v x) (1,0)<0)
    (aB:a≤b) :
    let B:=T b-T a
    0≤B ∧∀x∈Icc a b,‖γ x-γ a‖≤B ∧
      ∀i:Fin k,
        (((mpActualAmbientRadius (P.center i) (γ a))⁻¹+(1/(P.mass i)^2)*B)⁻¹)
          ≤mpActualAmbientRadius (P.center i) (γ x) := by
  intro B
  have H (x:ℝ) (xI:x∈Ioo a b) :=
    norm_MP_real_causal_clock_speed_without_reparametrization P γ x (T x) (t x) (v x)
      (X x ⟨xI.1.le,xI.2.le⟩) (C x xI) (F x xI)
  have M : MonotoneOn T (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) S
    · rw [interior_Icc]
      exact fun x X=>(TD x X).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x X
      rw [(TD x X).deriv]
      exact (H x X).1.le
  have aI : a∈Icc a b:=⟨le_rfl,aB⟩
  have bI : b∈Icc a b:=⟨aB,le_rfl⟩
  have B0 : 0≤B := sub_nonneg.mpr (M aI bI aB)
  refine ⟨B0,?_⟩
  intro x Xx
  have J : Icc a x⊆Icc a b := fun s Z=>⟨Z.1,Z.2.trans Xx.2⟩
  have K : Ioo a x⊆Ioo a b := fun s Z=>⟨Z.1,Z.2.trans_le Xx.2⟩
  have E : T x-T a≤B := sub_le_sub_right (M Xx bI Xx.2) _
  refine ⟨(norm_MP_actual_spatial_clock_derivative_budget γ v T t a x (G.mono J)
    (S.mono J) (fun y Y=>GD y (K Y)) (fun y Y=>TD y (K Y))
    (fun y Y=>(H y (K Y)).2.1) Xx.1).trans E,?_⟩
  intro i
  let r:=fun y=>mpActualAmbientRadius (P.center i) (γ y)
  let f:=fun y=>(r y)⁻¹
  let C₀:=1/(P.mass i)^2
  have R0 (y:ℝ) (Y:y∈Icc a b) : 0<r y :=
    (norm_MP_actual_ambient_radius_smooth_away (P.center i) (γ y) (X y Y i)).2
  have Fc : ContinuousOn f (Icc a x) := by
    intro y Y
    have R := (norm_MP_actual_ambient_radius_smooth_away (P.center i) (γ y) (X y (J Y) i)).1
    have h : ContinuousWithinAt r (Icc a x) y := R.continuousAt.comp_continuousWithinAt ((G.mono J) y Y)
    exact h.inv₀ (R0 y (J Y)).ne'
  let D:=fun y=> -(spatialDot (γ y-P.center i) (v y)/(r y)^3)
  have FD (y:ℝ) (Y:y∈Ioo a x) : HasDerivAt f (D y) y :=
    norm_MP_true_inverse_radius_hasDerivAt γ y (v y) (P.center i) (GD y (K Y))
      (X y ⟨(K Y).1.le,(K Y).2.le⟩ i)
  have U := norm_MP_actual_scalar_clock_derivative_budget f T D t a x C₀ Fc (S.mono J)
    FD (fun y Y=>TD y (K Y)) (fun y Y=>(H y (K Y)).2.2 i) Xx.1
  have A : f x≤f a+C₀*B := by
    have L := mul_le_mul_of_nonneg_left E (show 0≤C₀ by positivity)
    linarith only [(abs_le.mp U).2,L]
  have c0 : 0<f a+C₀*B := add_pos_of_pos_of_nonneg (inv_pos.mpr (R0 a aI)) (by positivity)
  rw [inv_eq_one_div]
  apply (div_le_iff₀ c0).2
  have O := mul_le_mul_of_nonneg_left A (R0 x Xx).le
  rwa [show r x*f x=1 from mul_inv_cancel₀ (R0 x Xx).ne'] at O

end
end EMClassification
#print axioms EMClassification.norm_MP_real_causal_clock_speed_without_reparametrization
#print axioms EMClassification.norm_MP_original_clock_slab_away_from_every_center
