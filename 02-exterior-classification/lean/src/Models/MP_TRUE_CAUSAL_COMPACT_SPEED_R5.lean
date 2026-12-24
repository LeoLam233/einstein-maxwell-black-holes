import TOD2_MP_OPTICAL_PRICE_R3
import TOD2_REALIZATION_MP_ACTUAL_EXTERIOR_JET_REGULARITY
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! C30R §9: actual causal speed for both ordinary spatial
coordinates and the reciprocal radius of every puncture.
A finite amount of the original physical τ therefore cannot
reach any of the finitely many punctures. -/
namespace EMClassification
open Set Filter Function
open scoped Topology BigOperators
noncomputable section
set_option maxRecDepth 4370
set_option maxHeartbeats 3950000

theorem norm_mp_physical_coordinate_sup_le_Euclidean (v:Spatial) :
    ‖v‖≤normMPEuclidean v := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i=>?_
  rw [Real.norm_eq_abs]
  have q : (v i)^2≤spatialDot v v := by
    unfold spatialDot
    have t := Finset.single_le_sum (f:=fun j:Fin 3=>v j*v j)
      (fun j _=>mul_self_nonneg (v j)) (Finset.mem_univ i)
    simpa only [pow_two] using t
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Real.sqrt_nonneg _)
  rw [sq_abs]
  change (v i)^2≤(normMPEuclidean v)^2
  rwa [norm_mp_norm_squares]

theorem norm_mp_physical_dot_abs_Cauchy (u v:Spatial) :
    |spatialDot u v|≤normMPEuclidean u*normMPEuclidean v := by
  by_cases h:u=0
  · subst u
    simp [spatialDot,normMPEuclidean]
  have p : 0<spatialDot u u := norm_mp_spatial_dot_self_pos _ h
  let t := spatialDot u v/spatialDot u u
  have E : 0≤spatialDot (v-t • u) (v-t • u) := norm_mp_dot_nonnegative _
  have read : spatialDot (v-t • u) (v-t • u)=
      spatialDot v v-2*t*spatialDot u v+t^2*spatialDot u u := by
    have h (i:Fin 3) :
        (v i-t*u i)*(v i-t*u i)=v i*v i-(2*t)*(u i*v i)+t^2*(u i*u i) := by ring
    unfold spatialDot
    have z : (∑i:Fin 3,(v-t • u) i*(v-t • u) i)=
        ∑i:Fin 3,(v i*v i-(2*t)*(u i*v i)+t^2*(u i*u i)) := by
      exact Finset.sum_congr rfl (fun i _=>h i)
    rw [z,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  have U : t*spatialDot u u=spatialDot u v := div_mul_cancel₀ _ p.ne'
  have Q : (spatialDot u v)^2≤spatialDot u u*spatialDot v v := by
    rw [read] at E
    have q := mul_nonneg p.le E
    have uq := congrArg (fun z:ℝ=>z^2) U
    have us := congrArg (fun z:ℝ=>z*spatialDot u v) U
    nlinarith only [q,uq,us]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [sq_abs,mul_pow]
  change (spatialDot u v)^2≤(normMPEuclidean u)^2*(normMPEuclidean v)^2
  rw [norm_mp_norm_squares,norm_mp_norm_squares]
  exact Q

theorem norm_MP_true_inverse_radius_hasDerivAt
    (γ:ℝ→Spatial) (t:ℝ) (v c:Spatial)
    (dγ:HasDerivAt γ v t) (away:γ t≠c) :
    let r := mpActualAmbientRadius c (γ t)
    HasDerivAt (fun u=>(mpActualAmbientRadius c (γ u))⁻¹) (-(spatialDot (γ t-c) v/r^3)) t := by
  intro r
  have q := norm_MP_actual_ambient_radius_smooth_away c (γ t) away
  have dr : HasFDerivAt (mpActualAmbientRadius c) (fderiv ℝ (mpActualAmbientRadius c) (γ t)) (γ t) :=
    (q.1.differentiableAt (by simp)).hasFDerivAt
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  have lin : HasDerivAt (fun s:ℝ=>γ t+s • v) v 0 := by
    have h := (L.hasFDerivAt (x:=(0:ℝ))).const_add (γ t)
    simpa only [L,ContinuousLinearMap.toSpanSingleton_apply,one_smul] using h.hasDerivAt
  have dr₀ : HasFDerivAt (mpActualAmbientRadius c) (fderiv ℝ (mpActualAmbientRadius c) (γ t)) (γ t+(0:ℝ) • v) := by simpa using dr
  have native := dr₀.comp_hasDerivAt 0 lin
  have word := native.unique (norm_MP_ambient_radius_scalar_line_derivative c (γ t) v away)
  have R₂ : HasDerivAt (fun y=>mpActualAmbientRadius c (γ y)) (spatialDot (γ t-c) v/r) t := by
    have e := dr.comp_hasDerivAt t dγ
    exact word ▸ e
  have rr : 0<r := q.2
  have e := R₂.inv rr.ne'
  convert e using 1
  field_simp [rr.ne']
  change -spatialDot (γ t-c) v = -(spatialDot (γ t-c) v*r^2/r^2)
  rw [mul_div_cancel_right₀ _ (sq_pos_of_pos rr).ne']

theorem norm_MP_same_real_reciprocal_radius_causal_derivative_bound
    {k:ℕ} (P:MPCenters k) (γ:ℝ→Spatial) (t:ℝ) (v:Spatial) (i:Fin k)
    (vder:HasDerivAt γ v t) (inside:∀j,γ t≠P.center j)
    (causal:P.metric (t,⟨γ t,inside⟩) (1,v) (1,v)≤0)
    (future:P.metric (t,⟨γ t,inside⟩) (1,v) (1,0)<0) :
    ‖v‖≤1 ∧ |deriv (fun t=>(mpActualAmbientRadius (P.center i) (γ t))⁻¹) t|≤1/(P.mass i)^2 := by
  let x:P.Exterior := ⟨γ t,inside⟩
  let r := mpActualAmbientRadius (P.center i) (γ t)
  have r0 : 0<r := (norm_MP_actual_ambient_radius_smooth_away (P.center i) (γ t) (inside i)).2
  have H := (norm_mp_static_optical_speed P (t,x) (1,v) causal future).2
  have H1 := (norm_mp_actual_harmonic_margin P x).1
  have P₀ := pow_le_pow_left₀ zero_le_one H1 2
  have b : normMPEuclidean v≤1 := by
    have chain : 1^2*normMPEuclidean v≤1 :=
      (mul_le_mul_of_nonneg_right P₀ (Real.sqrt_nonneg (spatialDot v v))).trans H
    simpa only [one_pow,one_mul] using chain
  refine ⟨(norm_mp_physical_coordinate_sup_le_Euclidean v).trans b,?_⟩
  rw [(norm_MP_true_inverse_radius_hasDerivAt γ t v (P.center i) vder (inside i)).deriv]
  change |-(spatialDot (γ t-P.center i) v/r^3)|≤_
  rw [abs_neg,abs_div,abs_of_nonneg (by positivity : 0≤r^3)]
  have d := norm_mp_physical_dot_abs_Cauchy (γ t-P.center i) v
  have e : normMPEuclidean (γ t-P.center i)=r := rfl
  rw [e] at d
  calc
    _≤r*normMPEuclidean v/r^3 := div_le_div_of_nonneg_right d (pow_nonneg r0.le _)
    _=normMPEuclidean v/r^2 := by field_simp [r0.ne']
    _≤_ := norm_mp_center_inverse_speed_price P (t,x) (1,v) causal future i

end
end EMClassification
#print axioms EMClassification.norm_mp_physical_coordinate_sup_le_Euclidean
#print axioms EMClassification.norm_mp_physical_dot_abs_Cauchy
#print axioms EMClassification.norm_MP_true_inverse_radius_hasDerivAt
#print axioms EMClassification.norm_MP_same_real_reciprocal_radius_causal_derivative_bound
