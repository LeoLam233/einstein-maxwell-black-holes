import TOD4_SCHAUDER_NEWTON_ACTUAL_POLAR_POLE_R7
import integration_tod3.RecoveryActualGreenPoleLimit
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! C30R L5327--5337. Actual 3D spherical normal flux of the same
Euclidean Green kernel. The shrinking-center contribution is
fixed by the actual 4π sphere measure, with a uniform bound from
the genuine first derivative of the same potential. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric MeasureTheory Tod4
open scoped Topology
noncomputable section

def actualMPGreenKernel (a y : SpaceModel) : ℝ := ‖y-a‖⁻¹

def actualMPGreenSpherePoint (a : SpaceModel) (r : ℝ) (ω : GraphUnitSphere) : SpaceModel :=
  a+r • ω.val

def actualMPGreenSphereDensity (V : SpaceModel→ℝ) (a : SpaceModel) (r : ℝ)
    (ω : GraphUnitSphere) : ℝ :=
  r*fderiv ℝ V (actualMPGreenSpherePoint a r ω) ω.val+V (actualMPGreenSpherePoint a r ω)

theorem actual_MP_sphere_ray_unit (ω : GraphUnitSphere) : ‖ω.val‖=1 := by
  simpa only [mem_sphere,dist_zero_right] using ω.property

theorem actual_MP_sphere_ray_dist (a : SpaceModel) (r : ℝ) (ω : GraphUnitSphere) :
    dist (actualMPGreenSpherePoint a r ω) a=|r| := by
  rw [dist_eq_norm,actualMPGreenSpherePoint,add_sub_cancel_left,norm_smul,
    actual_MP_sphere_ray_unit,mul_one,Real.norm_eq_abs]

theorem actual_MP_Green_kernel_ray (a : SpaceModel) (r : ℝ) (ω : GraphUnitSphere) (rp : 0<r) :
    actualMPGreenKernel a (actualMPGreenSpherePoint a r ω)=r⁻¹ := by
  unfold actualMPGreenKernel
  rw [←dist_eq_norm,actual_MP_sphere_ray_dist,abs_of_pos rp]

theorem actual_MP_Green_kernel_radial_derivative (a : SpaceModel) (r : ℝ)
    (ω : GraphUnitSphere) (rp : 0<r) :
    deriv (fun s=>actualMPGreenKernel a (actualMPGreenSpherePoint a s ω)) r= -(r^2)⁻¹ := by
  have E : (fun s=>actualMPGreenKernel a (actualMPGreenSpherePoint a s ω))=ᶠ[𝓝 r]
      (fun s : ℝ=>s⁻¹) := by
    have R : ∀ᶠ s : ℝ in 𝓝 r,0<s := Ioi_mem_nhds rp
    exact R.mono (fun s hs=>actual_MP_Green_kernel_ray a s ω hs)
  rw [E.deriv_eq]
  have D := ((hasDerivAt_id r).inv rp.ne').deriv
  have J : ((id : ℝ→ℝ)⁻¹)=(fun s : ℝ=>s⁻¹) := rfl
  rw [J] at D
  rw [D]
  change (-1:ℝ)/r^2= -(r^2)⁻¹
  ring

theorem actual_MP_Green_sphere_face_density (V : SpaceModel→ℝ) (a : SpaceModel) (r : ℝ)
    (ω : GraphUnitSphere) (rp : 0<r) :
    let y := actualMPGreenSpherePoint a r ω
    r^2*(actualMPGreenKernel a y*fderiv ℝ V y ω.val-
      V y*deriv (fun s=>actualMPGreenKernel a (actualMPGreenSpherePoint a s ω)) r)=
      actualMPGreenSphereDensity V a r ω := by
  dsimp only
  rw [actual_MP_Green_kernel_ray a r ω rp,actual_MP_Green_kernel_radial_derivative a r ω rp]
  unfold actualMPGreenSphereDensity
  field_simp [rp.ne']
  ring

theorem actual_MP_sphere_density_uniform_center
    (V : SpaceModel→ℝ) (a : SpaceModel) (vc : ContinuousAt V a)
    (dc : ContinuousAt (fderiv ℝ V) a) :
    ∀ ε : ℝ, (0 < ε) → ∃ δ : ℝ, (0 < δ) ∧
      ∀ r : ℝ, (0 < r) → (r < δ) → ∀ ω : GraphUnitSphere,
      |actualMPGreenSphereDensity V a r ω-V a| < ε := by
  intro ε ep
  let K := ‖fderiv ℝ V a‖+1
  have Kp : 0<K := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  obtain ⟨δ₀,p₀,H₀⟩ := Metric.continuousAt_iff.mp vc (ε/2) (by linarith)
  obtain ⟨δ₁,p₁,H₁⟩ := Metric.continuousAt_iff.mp dc 1 one_pos
  refine ⟨min δ₀ (min δ₁ (ε/(2*K))),lt_min p₀ (lt_min p₁ (div_pos ep (mul_pos (by norm_num) Kp))),?_⟩
  intro r rp hr ω
  let y := actualMPGreenSpherePoint a r ω
  have d : dist y a=r := by rw [actual_MP_sphere_ray_dist,abs_of_pos rp]
  have r₀ : r<δ₀ := hr.trans_le (min_le_left _ _)
  have r₁ : r<δ₁ := (hr.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have r₂ : r<ε/(2*K) := (hr.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have h₀ := H₀ (show dist y a<δ₀ by rwa [d])
  have H := H₁ (show dist y a<δ₁ by rwa [d])
  have T : ‖fderiv ℝ V y-fderiv ℝ V a‖<1 := by simpa only [dist_eq_norm] using H
  have J : ‖fderiv ℝ V y‖≤K := by
    calc
      _=‖(fderiv ℝ V y-fderiv ℝ V a)+fderiv ℝ V a‖ := by rw [sub_add_cancel]
      _≤‖fderiv ℝ V y-fderiv ℝ V a‖+‖fderiv ℝ V a‖ := norm_add_le _ _
      _≤K := by dsimp [K]; linarith only [T]
  have B : |fderiv ℝ V y ω.val| ≤ K := by
    have U := (fderiv ℝ V y).le_opNorm ω.val
    simpa only [actual_MP_sphere_ray_unit,mul_one,Real.norm_eq_abs] using U.trans
      (mul_le_mul_of_nonneg_right J (norm_nonneg ω.val))
  have R : r*K<ε/2 := by
    have R' := (lt_div_iff₀ (mul_pos (show (0:ℝ)<2 by norm_num) Kp)).mp r₂
    linarith only [R']
  rw [Real.dist_eq] at h₀
  change |r*fderiv ℝ V y ω.val+V y-V a| < ε
  calc
    _=|r*fderiv ℝ V y ω.val+(V y-V a)| := by rw [←add_sub_assoc]
    _≤|r*fderiv ℝ V y ω.val|+|V y-V a| := abs_add_le _ _
    _=r*|fderiv ℝ V y ω.val|+|V y-V a| := by rw [abs_mul,abs_of_pos rp]
    _<ε/2+ε/2 := add_lt_add ((mul_le_mul_of_nonneg_left B rp.le).trans_lt R) h₀
    _=ε := by ring

theorem actual_MP_Green_inner_center_flux_limit
    (V : SpaceModel→ℝ) (a : SpaceModel) (vc : ContinuousAt V a)
    (dc : ContinuousAt (fderiv ℝ V) a)
    (iv : ∀ᶠ r in 𝓝[Set.Ioi (0:ℝ)] (0:ℝ),
      Integrable (actualMPGreenSphereDensity V a r) (volume : Measure SpaceModel).toSphere) :
    Tendsto (fun r=>-(∫ ω : GraphUnitSphere,actualMPGreenSphereDensity V a r ω
      ∂(volume : Measure SpaceModel).toSphere)) (𝓝[Set.Ioi (0:ℝ)] (0:ℝ)) (𝓝 (-4*Real.pi*V a)) := by
  let μ := (volume : Measure SpaceModel).toSphere
  let area := 4*Real.pi
  have p : 0<area := mul_pos (by norm_num) Real.pi_pos
  have areaEq : μ.real univ=area := actualNewton_sphere_area
  have L : Tendsto (fun r=>∫ ω : GraphUnitSphere,actualMPGreenSphereDensity V a r ω ∂μ)
      (𝓝[Set.Ioi (0:ℝ)] (0:ℝ)) (𝓝 (area*V a)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨δ,δp,hδ⟩ := actual_MP_sphere_density_uniform_center V a vc dc
      (ε/(2*area)) (div_pos ep (mul_pos (by norm_num) p))
    have B : ∀ᶠ r : ℝ in 𝓝[Set.Ioi (0:ℝ)] (0:ℝ),r<δ :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds δp)
    filter_upwards [iv,B,self_mem_nhdsWithin] with r ir rδ pr
    let G := actualMPGreenSphereDensity V a r
    have q (ω : GraphUnitSphere) : |G ω-V a| ≤ ε/(2*area) := (hδ r pr rδ ω).le
    have I : Integrable (fun ω=>G ω-V a) μ := ir.sub (integrable_const _)
    have J : |∫ ω,G ω-V a ∂μ| ≤ area*(ε/(2*area)) := by
      calc
        _≤∫ ω,|G ω-V a| ∂μ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (μ:=μ) (fun ω=>G ω-V a)
        _≤∫ _ : GraphUnitSphere,ε/(2*area) ∂μ :=
          integral_mono_ae I.abs (integrable_const _) (Eventually.of_forall q)
        _=_ := by rw [integral_const,areaEq,smul_eq_mul]
    rw [Real.dist_eq]
    have E : (∫ ω,G ω-V a ∂μ)=(∫ ω,G ω ∂μ)-area*V a := by
      rw [integral_sub ir (integrable_const _),integral_const,areaEq,smul_eq_mul]
    change |(∫ ω,G ω ∂μ)-area*V a| < ε
    rw [←E]
    have K : area*(ε/(2*area))=ε/2 := by field_simp [p.ne']
    exact J.trans_lt (by rw [K]; linarith)
  convert L.neg using 2
  dsimp [area]
  ring

#print axioms actual_MP_Green_sphere_face_density
#print axioms actual_MP_sphere_density_uniform_center
#print axioms actual_MP_Green_inner_center_flux_limit
end
end EMClassification.Tod3.Recovery

