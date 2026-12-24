import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_PRINCIPAL_CLOCK_BOUND_R2
import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_RADIAL_BARRIER_R2

/-! A uniform one-sided radial estimate in the same exact signed
KN collar, including its axes and its double root. The right side
uses a single physical clock for the whole sphere and vanishes at
the actual root. -/
namespace EMClassification.KNConverse
noncomputable section
set_option autoImplicit false

def knActualCollarPhysicalRadialRate (P:Parameters) : ℝ :=
  (outer P+1+|innerRoot P|)/(3*P.M/4)^2

theorem kn_actual_whole_sphere_uniform_causal_RADIAL_rate
    (P:Parameters) (ε r:ℝ) (e:ε^2=1) (R:3*P.M/4<r) (U:r≤outer P+1)
    (n:Fin 3→ℝ) (N:n 0^2+n 1^2=1-n 2^2) (v:KNModelVelocity)
    (future:0<v.1.1-ε*v.1.2)
    (causal:wholeSphereKNSignedCollarMetric (radialA P r) P.spin (radialDelta P r) ε n v v≤0) :
    0≤knActualCollarPhysicalRadialRate P ∧
    ε*v.1.2≤knActualCollarPhysicalRadialRate P * |r-outer P| * (v.1.1-ε*v.1.2) := by
  let C:=(3*P.M/4)^2
  let A:=radialA P r
  let δ:=radialDelta P r
  let σ:=wholeSphereSigma A P.spin n
  let h:=wholeSphereKNeta P.spin n v
  let z:=v.1.1-ε*v.1.2
  let l:=|r-outer P|
  let D:=outer P+1+|innerRoot P|
  have r0 : 0<r := by linarith only [P.mass_pos,R]
  have D0 : 0≤D := by
    unfold D
    linarith only [r0,U,abs_nonneg (innerRoot P)]
  have C0 : 0<C := sq_pos_of_pos (by linarith only [P.mass_pos])
  have ⟨CS,S,_⟩ := kn_actual_collar_radial_margin_and_clock_price P r R n
  change C≤σ at CS
  change 0<σ at S
  have factor : |δ|≤l*D := by
    have E : δ=(r-outer P)*(r-innerRoot P) := (kn_original_root_exact_and_nonnegative P r).1
    rw [E,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      |r-innerRoot P|=|r+(-innerRoot P)| := by rw [sub_eq_add_neg]
      _≤|r|+|-(innerRoot P)| := abs_add_le _ _
      _≤D := by rw [abs_of_pos r0,abs_neg];unfold D;linarith only [U]
  have b := kn_actual_whole_sphere_future_causal_radial_barrier P ε r e R n N v future causal
  have ⟨h0,hP⟩ := kn_actual_whole_sphere_principal_clock_component_bound P ε r e R n v future causal
  change δ/(2*σ)*h≥ε*v.1.2 at b
  change 0≤h at h0
  change h≤2*z at hP
  change 0≤D/C ∧ ε*v.1.2≤D/C*l*z
  refine ⟨div_nonneg D0 C0.le,?_⟩
  have Cden : |δ|/σ≤|δ|/C := div_le_div_of_nonneg_left (abs_nonneg _) C0 CS
  calc
    _≤δ/(2*σ)*h := b
    _≤|δ|/(2*σ)*h := mul_le_mul_of_nonneg_right
      ((div_le_div_iff_of_pos_right (mul_pos (by norm_num) S)).2 (le_abs_self δ)) h0
    _≤|δ|/(2*σ)*(2*z) := mul_le_mul_of_nonneg_left hP
      (div_nonneg (abs_nonneg _) (mul_pos (by norm_num) S).le)
    _=|δ|/σ*z := by field_simp [S.ne']
    _≤|δ|/C*z := mul_le_mul_of_nonneg_right Cden future.le
    _≤l*D/C*z := mul_le_mul_of_nonneg_right
      ((div_le_div_iff_of_pos_right C0).2 factor) future.le
    _=D/C*l*z := by ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_whole_sphere_uniform_causal_RADIAL_rate
