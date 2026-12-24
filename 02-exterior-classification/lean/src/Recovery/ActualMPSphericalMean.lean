import integration_tod3.RecoveryActualGreenSphereFamilies
import integration_tod3.RecoveryActualGreenOuterSphere
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The genuine spherical mean of the physical developed potential.
Its derivative is exactly the angular mean of the true radial
gradient, with the spherical flux divided by r². A compact annulus
pays differentiation under the real Haar integral. -/
namespace EMClassification.Tod3.Recovery
open Set Filter MeasureTheory Metric Function Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

def actualMPSphericalMean (V : SpaceModel→ℝ) (a : SpaceModel) (r : ℝ) : ℝ :=
  ∫ ang : GraphUnitSphere,V (actualMPGreenSpherePoint a r ang) ∂(volume : Measure SpaceModel).toSphere

set_option maxHeartbeats 650000 in
theorem actual_MP_spherical_mean_derivative_from_real_annulus
    (V : SpaceModel→ℝ) (a : SpaceModel) (Ω : Set SpaceModel) (O : IsOpen Ω)
    (Vc : ContDiffOn ℝ 1 V Ω) (u v r : ℝ) (u0 : 0<u) (hr : r∈Ioo u v)
    (shell : ∀ t∈Icc u v,∀ ang : GraphUnitSphere,actualMPGreenSpherePoint a t ang∈Ω) :
    HasDerivAt (actualMPSphericalMean V a) (actualMPOuterRadialFlux V a r/(r^2)) r := by
  let _ : CompactSpace GraphUnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0:SpaceModel) 1)
  let μ := (volume : Measure SpaceModel).toSphere
  let K := Icc u v ×ˢ (univ : Set GraphUnitSphere)
  let f := fun p : ℝ×GraphUnitSphere=>actualMPGreenSpherePoint a p.1 p.2
  let F := fun (t : ℝ) (ang : GraphUnitSphere)=>V (f (t,ang))
  let D := fun (t : ℝ) (ang : GraphUnitSphere)=>fderiv ℝ V (f (t,ang)) ang.val
  have fc : Continuous f :=
    continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
  have mp : MapsTo f K Ω := fun p hp=>shell p.1 hp.1 p.2
  have Fc : ContinuousOn (fun p : ℝ×GraphUnitSphere=>F p.1 p.2) K :=
    Vc.continuousOn.comp fc.continuousOn mp
  have DF : ContDiffOn ℝ 0 (fderiv ℝ V) Ω := Vc.fderiv_of_isOpen O (by norm_num)
  have Dc : ContinuousOn (fun p : ℝ×GraphUnitSphere=>D p.1 p.2) K :=
    (DF.continuousOn.comp fc.continuousOn mp).clm_apply
      (continuous_subtype_val.comp continuous_snd).continuousOn
  have clean (Q : ℝ → GraphUnitSphere → ℝ)
      (Qc : ContinuousOn (fun p : ℝ×GraphUnitSphere=>Q p.1 p.2) K)
      (t : ℝ) (ht : t∈Icc u v) : Continuous (Q t) := by
    let c : GraphUnitSphere → ℝ×GraphUnitSphere := fun ang=>(t,ang)
    have C : Continuous c := (show Continuous (fun _ : GraphUnitSphere=>t) from continuous_const).prodMk continuous_id
    have m : MapsTo c univ K := fun _ _=>⟨ht,trivial⟩
    have W : ContinuousOn ((fun p : ℝ×GraphUnitSphere=>Q p.1 p.2) ∘ c) univ :=
      Qc.comp C.continuousOn m
    exact continuousOn_univ.mp W
  have cleanF := clean F Fc
  have cleanD := clean D Dc
  have FI (t : ℝ) (ht : t∈Icc u v) : Integrable (F t) μ :=
    (cleanF t ht).integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have Kc : IsCompact K := isCompact_Icc.prod isCompact_univ
  obtain ⟨M,hM⟩ := (Kc.image_of_continuousOn Dc).isBounded.exists_norm_le
  have bound (t : ℝ) (ht : t∈Icc u v) (ang : GraphUnitSphere) : ‖D t ang‖≤M :=
    hM _ ⟨(t,ang),⟨ht,trivial⟩,rfl⟩
  have hrad (t : ℝ) (ht : t∈Icc u v) (ang : GraphUnitSphere) :
      HasDerivAt (fun s=>F s ang) (D t ang) t := by
    have hh := (hasDerivAt_const t a).add ((hasDerivAt_id t).smul_const ang.val)
    have ff : ((fun _ : ℝ=>a)+(fun s=>id s • ang.val))=(fun s=>f (s,ang)) := rfl
    rw [ff,one_smul,zero_add] at hh
    have ft : f (t,ang)∈Ω := mp ⟨ht,trivial⟩
    have va := ((Vc _ ft).contDiffAt (O.mem_nhds ft)).differentiableAt one_ne_zero
    exact va.hasFDerivAt.comp_hasDerivAt t hh
  have ri : r∈Icc u v := ⟨hr.1.le,hr.2.le⟩
  have E : ∀ᶠ t in 𝓝 r,t∈Icc u v := Icc_mem_nhds hr.1 hr.2
  obtain ⟨dI,H⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (F:=F) (F':=D) (s:=Icc u v) (x₀:=r) (bound:=fun _=>M)
    (Icc_mem_nhds hr.1 hr.2) (E.mono (fun t ht=>(cleanF t ht).aestronglyMeasurable))
    (FI r ri) (cleanD r ri).aestronglyMeasurable
    (Eventually.of_forall (fun ang t ht=>bound t ht ang)) (integrable_const M)
    (Eventually.of_forall (fun ang t ht=>hrad t ht ang))
  change HasDerivAt (actualMPSphericalMean V a) (∫ ang,D r ang ∂μ) r at H
  refine H.congr_deriv ?_
  have rp : 0<r := u0.trans hr.1
  unfold actualMPOuterRadialFlux
  change (∫ ang,D r ang ∂μ)=(∫ ang,r^2*D r ang ∂μ)/(r^2)
  rw [integral_const_mul]
  field_simp [rp.ne']

theorem actual_MP_spherical_mean_constant_flux_solution
    (V : SpaceModel→ℝ) (a : SpaceModel) (D c : ℝ) (D0 : 0<D)
    (der : ∀ r∈Ioo (0:ℝ) D,HasDerivAt (actualMPSphericalMean V a) (c/r^2) r) :
    ∃ A : ℝ,∀ r∈Ioo (0:ℝ) D,actualMPSphericalMean V a r=A-c/r := by
  let q := fun r : ℝ=>actualMPSphericalMean V a r+c/r
  have qz (r : ℝ) (h : r∈Ioo (0:ℝ) D) : HasDerivAt q 0 r := by
    have K := ((hasDerivAt_id r).inv (show r≠0 from h.1.ne')).const_mul c
    have X := (der r h).add K
    change HasDerivAt (fun z=>actualMPSphericalMean V a z+c*z⁻¹) _ r at X
    have f : (fun z=>actualMPSphericalMean V a z+c*z⁻¹)=q := funext (fun _=>by unfold q; rw [div_eq_mul_inv])
    rw [f] at X
    convert X using 1
    simp only [id_eq]
    field_simp [show r≠0 from h.1.ne']
    ring
  let s := D/2
  have hs : s∈Ioo (0:ℝ) D := by
    change 0<D/2 ∧ D/2<D
    constructor <;> linarith
  refine ⟨q s,?_⟩
  intro r hr
  have E := (convex_Ioo (0:ℝ) D).norm_image_sub_le_of_norm_deriv_le
    (fun t ht=>(qz t ht).differentiableAt)
    (fun t ht=>by rw [(qz t ht).deriv,norm_zero])
    hs hr
  simp only [zero_mul] at E
  have e := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm E (norm_nonneg _)))
  unfold q at e
  linarith only [e]

#print axioms actual_MP_spherical_mean_derivative_from_real_annulus
#print axioms actual_MP_spherical_mean_constant_flux_solution
end
end EMClassification.Tod3.Recovery
