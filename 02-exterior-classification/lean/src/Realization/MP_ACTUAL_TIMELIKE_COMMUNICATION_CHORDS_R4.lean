import TOD2_MP_OPTICAL_PRICE_R3
import TOD2_REALIZATION_MP_ACTUAL_EXTERIOR_JET_REGULARITY

/-! Original MP §9.2, two-way communication. Slow both physical
chords in the true static metric. One time bound pays the entire
compact chord and the reverse chord, not a pointwise choice. -/
namespace EMClassification
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem norm_mp_original_one_chord_has_a_single_timelike_clock
    {k:ℕ} (P:MPCenters k) (a b:Spatial)
    (away:∀s:ℝ,∀i,a+s • (b-a)≠P.center i) :
    ∃T>0,∀s∈Icc (0:ℝ) 1,∀τ:ℝ,
      let x : P.Exterior := ⟨a+s • (b-a),away s⟩
      (P.metric (τ,x) (T,b-a) (T,b-a)<0 ∧ P.metric (τ,x) (T,b-a) (1,0)<0) ∧
      (P.metric (τ,x) (T,a-b) (T,a-b)<0 ∧ P.metric (τ,x) (T,a-b) (1,0)<0) := by
  let γ := fun s:ℝ=>a+s • (b-a)
  let h := fun s:ℝ=>P.actualMPAmbientH (γ s)
  have cγ : Continuous γ := by unfold γ;fun_prop
  have hc : Continuous h := continuous_iff_continuousAt.mpr (fun s=>by
    let x : P.Exterior := ⟨γ s,away s⟩
    have H : ContinuousAt P.actualMPAmbientH (γ s) :=
      (P.actualMP_native_exterior_smooth_field_and_axis_gradient x).1.continuousAt
    exact H.comp cγ.continuousAt)
  have bounded := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).image hc
  obtain ⟨C,upper⟩ := bounded.bddAbove
  have posC : 0<C := by
    have at0 : h 0≤C := upper ⟨0,by norm_num,rfl⟩
    exact (P.actualMPAmbientH_pos (γ 0)).trans_le at0
  let r := normMPEuclidean (b-a)
  have r0 : 0≤r := Real.sqrt_nonneg _
  let T := C^2*r+1
  have t0 : 0<T := by unfold T;positivity
  refine ⟨T,t0,?_⟩
  intro s hs τ x
  have Hp : 0<h s := P.actualMPAmbientH_pos _
  have HC : h s≤C := upper ⟨s,hs,rfl⟩
  have Hx : P.H x=h s := rfl
  have hm : (h s)^2*r<T := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Hp.le HC 2) r0).trans_lt
    (by unfold T;linarith)
  have sm : ((h s)^2*r)^2<T^2 := by
    have h : 0≤(h s)^2*r := by positivity
    have p := mul_pos (sub_pos.mpr hm) (add_pos_of_nonneg_of_pos h t0)
    nlinarith only [p]
  have word : (h s)^(-2:ℤ)=((h s)^2)⁻¹ := by norm_num [zpow_neg]
  have sig : spatialDot (a-b) (a-b)=r^2 := by
    have h : a-b=-(b-a) := by abel
    rw [h,norm_mp_norm_squares]
    simp only [spatialDot,Pi.neg_apply,neg_mul_neg]
  have fwd : P.metric (τ,x) (T,b-a) (T,b-a)<0 := by
    change -(P.H x)^(-2:ℤ)*T*T+(P.H x)^2*spatialDot (b-a) (b-a)<0
    rw [Hx,word,←norm_mp_norm_squares]
    change -((h s)^2)⁻¹*T*T+(h s)^2*r^2<0
    have neg : (h s)^2*(-((h s)^2)⁻¹*T*T+(h s)^2*r^2)<0 := by
      calc
        _=((h s)^2*r)^2-T^2 := by field_simp [Hp.ne'];ring
        _<0 := sub_neg.mpr sm
    by_contra! p
    exact (not_le_of_gt neg) (mul_nonneg (sq_nonneg (h s)) p)
  have rev : P.metric (τ,x) (T,a-b) (T,a-b)<0 := by
    have t : P.metric (τ,x) (T,a-b) (T,a-b)=P.metric (τ,x) (T,b-a) (T,b-a) := by
      change - (P.H x)^(-2:ℤ)*T*T+(P.H x)^2*spatialDot (a-b) (a-b)=
        -(P.H x)^(-2:ℤ)*T*T+(P.H x)^2*spatialDot (b-a) (b-a)
      rw [sig,←norm_mp_norm_squares]
    rw [t]
    exact fwd
  have f (v:Spatial) : P.metric (τ,x) (T,v) (1,0)<0 := by
    change -(P.H x)^(-2:ℤ)*T*1+(P.H x)^2*spatialDot v 0<0
    rw [Hx,word,show spatialDot v 0=0 by simp [spatialDot],mul_zero,add_zero,mul_one]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr (sq_pos_of_pos Hp))) t0
  exact ⟨⟨fwd,f _⟩,⟨rev,f _⟩⟩

end
end EMClassification
#print axioms EMClassification.norm_mp_original_one_chord_has_a_single_timelike_clock
