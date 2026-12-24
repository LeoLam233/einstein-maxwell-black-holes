import integration_tod3.RecoveryActualGreenSphericalFace

/-! C30R L5333--5337. The true Euclidean outer sphere term retains
the original total flux, then vanishes under the original V→0.
The result uses the actual common sphere center a. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric MeasureTheory Tod4
open scoped Topology
noncomputable section

def actualMPOuterRadialFlux (V : SpaceModel→ℝ) (a : SpaceModel) (r : ℝ) : ℝ :=
  ∫ ω : GraphUnitSphere,
    r^2*fderiv ℝ V (actualMPGreenSpherePoint a r ω) ω.val ∂(volume : Measure SpaceModel).toSphere

theorem actual_MP_Green_unsigned_outer_sphere_read
    (V : SpaceModel→ℝ) (a : SpaceModel) (r : ℝ) (_rp : 0<r)
    (Vint : Integrable (fun ω : GraphUnitSphere=>V (actualMPGreenSpherePoint a r ω))
      (volume : Measure SpaceModel).toSphere)
    (Dint : Integrable (fun ω : GraphUnitSphere=>fderiv ℝ V (actualMPGreenSpherePoint a r ω) ω.val)
      (volume : Measure SpaceModel).toSphere) :
    (∫ ω : GraphUnitSphere,actualMPGreenSphereDensity V a r ω ∂(volume : Measure SpaceModel).toSphere)=
      r⁻¹*actualMPOuterRadialFlux V a r+
        ∫ ω : GraphUnitSphere,V (actualMPGreenSpherePoint a r ω) ∂(volume : Measure SpaceModel).toSphere := by
  unfold actualMPGreenSphereDensity actualMPOuterRadialFlux
  rw [integral_add (Dint.const_mul _) Vint,integral_const_mul,integral_const_mul]
  field_simp [_rp.ne']

theorem actual_MP_sphere_uniform_escape
    (a : SpaceModel) (r : ℝ) (ω : GraphUnitSphere) (t : ℝ)
    (rpos : 0<r) (b : t+‖a‖≤r) :
    t≤‖actualMPGreenSpherePoint a r ω‖ := by
  let y := actualMPGreenSpherePoint a r ω
  have R := actual_MP_sphere_ray_dist a r ω
  rw [abs_of_pos rpos,dist_eq_norm] at R
  have L := norm_sub_le y a
  change ‖y-a‖=r at R
  change t≤‖y‖
  linarith only [R,L,b]

theorem actual_MP_outer_Green_sphere_flux_vanishes
    (V : SpaceModel→ℝ) (a : SpaceModel) (R : ℕ→ℝ)
    (Rp : ∀ n,0<R n) (Rinf : Tendsto R atTop atTop)
    (decay : ∀ ε : ℝ, (0 < ε) → ∃ T : ℝ, ∀ y : SpaceModel, (T ≤ ‖y‖) → abs (V y) ≤ ε)
    (Vint : ∀ n,Integrable (fun ω : GraphUnitSphere=>V (actualMPGreenSpherePoint a (R n) ω))
      (volume : Measure SpaceModel).toSphere)
    (Dint : ∀ n,Integrable (fun ω : GraphUnitSphere=>fderiv ℝ V (actualMPGreenSpherePoint a (R n) ω) ω.val)
      (volume : Measure SpaceModel).toSphere)
    (flux : ∀ n,actualMPOuterRadialFlux V a (R n)= -4*Real.pi) :
    Tendsto (fun n=>∫ ω : GraphUnitSphere,actualMPGreenSphereDensity V a (R n) ω
      ∂(volume : Measure SpaceModel).toSphere) atTop (𝓝 0) := by
  let μ := (volume : Measure SpaceModel).toSphere
  let area := 4*Real.pi
  have ap : 0<area := mul_pos (by norm_num) Real.pi_pos
  have areaEq : μ.real univ=area := actualNewton_sphere_area
  have Rv : Tendsto (fun n=>(R n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp Rinf
  have Vv : Tendsto (fun n=>∫ ω : GraphUnitSphere,V (actualMPGreenSpherePoint a (R n) ω) ∂μ) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨T,E⟩ := decay (ε/(2*area)) (div_pos ep (mul_pos (by norm_num) ap))
    filter_upwards [Rinf.eventually_ge_atTop (T+‖a‖)] with n N
    let W := fun ω : GraphUnitSphere=>V (actualMPGreenSpherePoint a (R n) ω)
    have b (ω : GraphUnitSphere) : |W ω|≤ε/(2*area) :=
      E _ (actual_MP_sphere_uniform_escape a (R n) ω T (Rp n) N)
    rw [Real.dist_eq,sub_zero]
    calc
      _≤∫ ω,|W ω| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=μ) W
      _≤∫ _ : GraphUnitSphere,ε/(2*area) ∂μ :=
        integral_mono_ae (Vint n).abs (integrable_const _) (Eventually.of_forall b)
      _<ε := by
        rw [integral_const,areaEq,smul_eq_mul]
        have K : area*(ε/(2*area))=ε/2 := by field_simp [ap.ne']
        rw [K]
        linarith
  have E (n : ℕ) := actual_MP_Green_unsigned_outer_sphere_read V a (R n) (Rp n) (Vint n) (Dint n)
  simp only [flux] at E
  have P := (Rv.mul_const (-4*Real.pi)).add Vv
  have Q : (fun n=>∫ ω : GraphUnitSphere,actualMPGreenSphereDensity V a (R n) ω
      ∂(volume : Measure SpaceModel).toSphere)=(fun n=>(R n)⁻¹*(-4*Real.pi)+
        ∫ ω : GraphUnitSphere,V (actualMPGreenSpherePoint a (R n) ω) ∂μ) := funext E
  rw [Q]
  simpa only [zero_mul,zero_add] using P

#print axioms actual_MP_Green_unsigned_outer_sphere_read
#print axioms actual_MP_sphere_uniform_escape
#print axioms actual_MP_outer_Green_sphere_flux_vanishes
end
end EMClassification.Tod3.Recovery

