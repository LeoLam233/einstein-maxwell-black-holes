import integration_tod3.RestActualHarmonicFarKillingTwist
import integration_tod3.RestActualHarmonicTwistRadial
import integration_tod3.RestActualAnnularDerivativeLipschitz

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def restActualWrittenCorrectedTwist
    (g : Cov2) (u v : SpaceTimeModel→ℝ) (sign : ℝ) (z : SpaceTimeModel) (a : Ix4) : ℝ :=
  sign*hodgeTwo g (restWrittenTimeExterior g) z 0 a-
    2*(u z*chartPartial v z a-v z*chartPartial u z a)

theorem rest_actual_written_twist_differential_log_price
    (g : Cov2) (u v : SpaceTimeModel→ℝ) (z : SpaceTimeModel) (σ r K Q J L P E : ℝ)
    (hs : σ=1 ∨ σ= -1) (r1 : 1≤r) (K0 : 0≤K) (Q0 : 0≤Q)
    (J0 : 0≤J) (_L0 : 0≤L) (P0 : 0≤P) (E0 : 0≤E)
    (hQ : ∀ a b,|restWrittenMetricInv g z a b|≤K)
    (hDef : ∀ a b,|restWrittenMetricInv g z a b-originalRestFlatMetric a b|≤Q/r)
    (hJ : ∀ a b : Ix4,|restWrittenMetricFirst g z a 0 b|≤J/r^2)
    (hL : ∀ a b : Ix3,|restWrittenMetricFirst g z a.succ 0 b.succ|≤L*((1+Real.log r)/r^3))
    (hρ : Real.sqrt (-(g z).det)≤P)
    (hu : |u z|≤E/r) (hv : |v z|≤E/r) (i : Ix3)
    (he : |chartPartial u z i.succ|≤E/r^2) (hm : |chartPartial v z i.succ|≤E/r^2) :
    |restActualWrittenCorrectedTwist g u v σ z i.succ|≤
      (P*(2*L+32*Q*(K+1)*J)+4*E^2)*((1+Real.log r)/r^3) := by
  have r0 : 0<r := zero_lt_one.trans_le r1
  let p : ℝ := (1+Real.log r)/r^3
  have log0 : 0≤Real.log r := Real.log_nonneg r1
  have p0 : 0≤p := by unfold p; positivity
  have p' : 1/r^3≤p := by
    unfold p
    exact div_le_div_of_nonneg_right (by linarith only [log0]) (by positivity)
  obtain ⟨D,S,Sk⟩ := rest_actual_Komar_time_exterior_spatial_curl_price g z (J/r^2) (L*p) hJ hL
  have Fc := rest_actual_Hodge_time_twist_price g (restWrittenTimeExterior g) z K (Q/r)
    (2*(J/r^2)) (2*(L*p)) P P0 hQ hDef D S hρ Sk i
  have hs' : |σ|=1 := by rcases hs with H | H <;> simp [H]
  have F : |σ*hodgeTwo g (restWrittenTimeExterior g) z 0 i.succ|≤
      P*(2*L+32*Q*(K+1)*J)*p := by
    rw [abs_mul,hs',one_mul]
    refine Fc.trans ?_
    have X : 16*(Q/r)*(K+1)*(2*(J/r^2))=(32*Q*(K+1)*J)*(1/r^3) := by
      field_simp [r0.ne']
      ring
    rw [X]
    have H := mul_le_mul_of_nonneg_left p' (by positivity : 0≤32*Q*(K+1)*J)
    have PP := mul_le_mul_of_nonneg_left H P0
    linarith only [PP]
  have T (a b : ℝ) (ha : |a|≤E/r) (hb : |b|≤E/r^2) : |a*b|≤E^2*(1/r^3) := by
    rw [abs_mul]
    refine (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp [r0.ne']
  have U := T (u z) (chartPartial v z i.succ) hu hm
  have V := T (v z) (chartPartial u z i.succ) hv he
  have B : |2*(u z*chartPartial v z i.succ-v z*chartPartial u z i.succ)|≤4*E^2*p := by
    rw [abs_mul,show |(2:ℝ)|=2 by norm_num]
    have H := mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add U V)) (by norm_num : (0:ℝ)≤2)
    have W := mul_le_mul_of_nonneg_left p' (by positivity : 0≤4*E^2)
    linarith only [H,W]
  unfold restActualWrittenCorrectedTwist
  exact ((abs_sub ..).trans (add_le_add F B)).trans_eq (by ring)

theorem rest_actual_radial_line_from_same_written_twist
    (ψ : SpaceTimeModel→ℝ) (τ : ℝ) (n : SpaceModel) (n1 : ‖n‖=1) (R C : ℝ)
    (R1 : 1≤R) (C0 : 0≤C)
    (hψ : ∀ r≥R,DifferentiableAt ℝ ψ (restTimeWrittenSlice τ (r • n)))
    (hd : ∀ r≥R,∀ a : Ix3,
      |chartPartial ψ (restTimeWrittenSlice τ (r • n)) a.succ|≤C*((1+Real.log r)/r^3))
    (lim : Tendsto (fun r : ℝ=>ψ (restTimeWrittenSlice τ (r • n))) atTop (𝓝 0))
    (r : ℝ) (hr : R≤r) :
    |ψ (restTimeWrittenSlice τ (r • n))|≤3*C*restActualTwistRadialPrimitive r := by
  let Ψ : SpaceModel→ℝ := fun x=>ψ (restTimeWrittenSlice τ x)
  let f : ℝ→ℝ := fun t=>Ψ (t • n)
  let d : ℝ→ℝ := fun t=>fderiv ℝ Ψ (t • n) n
  have DF (t : ℝ) (ht : R≤t) : DifferentiableAt ℝ Ψ (t • n) :=
    ((hψ t ht).hasFDerivAt.comp _ (rest_time_written_slice_hasFDerivAt τ (t • n))).differentiableAt
  have DF' (t : ℝ) (ht : R≤t) : HasDerivAt f (d t) t := by
    have ray : HasDerivAt (fun s : ℝ=>s • n) n t := by
      simpa only [id,one_smul] using (hasDerivAt_id t).smul_const n
    exact (DF t ht).hasFDerivAt.comp_hasDerivAt t ray
  have B (t : ℝ) (ht : R≤t) : |d t|≤(3*C)*((1+Real.log t)/t^3) := by
    have p0 : 0≤C*((1+Real.log t)/t^3) := by
      have t1 := R1.trans ht
      have log0 := Real.log_nonneg t1
      have t0 := zero_lt_one.trans_le t1
      positivity
    have H (a : Ix3) : |graphDir (endUnitAxis a) Ψ (t • n)|≤C*((1+Real.log t)/t^3) := by
      rw [rest_actual_on_same_slice_spatial_derivative ψ τ (t • n) (hψ t ht) a]
      exact hd t ht a
    have Z := rest_spatial_deriv_bound_from_actual_slots Ψ (t • n) _ p0 H
    rw [←Real.norm_eq_abs]
    exact ((ContinuousLinearMap.le_opNorm (fderiv ℝ Ψ (t • n)) n).trans
      (mul_le_mul_of_nonneg_right Z (norm_nonneg n))).trans_eq (by rw [n1,mul_one]; ring)
  exact rest_actual_normalized_twist_radial_log_rate f d R (3*C) R1 (by positivity) DF' lim B r hr

#print axioms rest_actual_written_twist_differential_log_price
#print axioms rest_actual_radial_line_from_same_written_twist
end
end EMClassification.Tod3.RestHarmonic