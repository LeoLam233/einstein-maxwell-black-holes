import integration_tod3.RecoveryActualMPSphericalMean
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! The actual Haar annular integral in the order needed for
the positive-pole estimate: the inner integral is the physical
sphere mean, followed by the genuine r² dr. This does not use
a modeled angular measure or a pointwise angular upper bound. -/
namespace EMClassification.Tod3.Recovery
open Set Filter MeasureTheory Metric Function Tod4
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

theorem actual_MP_Haar_polar_radial_first
    (F : SpaceModel→ℝ) (FI : Integrable F volume) (a : SpaceModel) :
    (∫ x,F x)=∫ r in Ioi (0:ℝ),
      r^2*(∫ ang : GraphUnitSphere,F (actualMPGreenSpherePoint a r ang) ∂(volume : Measure SpaceModel).toSphere) := by
  let μ : Measure SpaceModel := volume
  let g : SpaceModel→SpaceModel := fun y=>y+a
  let T := F ∘ g
  have P := measurePreserving_add_right μ a
  have et : Isometry g := by
    intro x y
    change edist (x+a) (y+a)=edist x y
    rw [edist_dist,edist_dist,dist_eq_norm,dist_eq_norm,add_sub_add_right_eq_sub]
  have T0 : Integrable T μ := (P.integrable_comp_emb et.isClosedEmbedding.measurableEmbedding).mpr FI
  let H := homeomorphUnitSphereProd SpaceModel
  let Q : GraphUnitSphere×GraphPositiveRay→ℝ := fun z=>T (z.2.val • z.1.val)
  let ext := ({0}ᶜ : Set SpaceModel)
  have hMeas : MeasurableSet ext := (measurableSet_singleton _).compl
  have dim : Module.finrank ℝ SpaceModel=3 := finrank_euclideanSpace_fin
  have he : Q ∘ H=T ∘ (Subtype.val : ext→SpaceModel) := by
    funext x
    have h : (H.symm (H x)).val=(H x).2.val • (H x).1.val := rfl
    rw [H.symm_apply_apply] at h
    exact congrArg T h.symm
  have Hmp : MeasurePreserving H (μ.comap (Subtype.val : ext→SpaceModel))
    (μ.toSphere.prod (Measure.volumeIoiPow 2)) := by
    have h := μ.measurePreserving_homeomorphUnitSphereProd
    rw [dim] at h
    exact h
  have TI : Integrable (T ∘ (Subtype.val : ext→SpaceModel)) (μ.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal hMeas).mp T0.integrableOn
  have QI : Integrable Q (μ.toSphere.prod (Measure.volumeIoiPow 2)) := by
    apply (Hmp.integrable_comp_emb (g:=Q) (Homeomorph.measurableEmbedding _)).mp
    rwa [he]
  have H₁ : (∫ x,T x ∂μ)=∫ x : ext,(Q ∘ H) x ∂μ.comap Subtype.val := by
    rw [he]
    change (∫ x,T x ∂μ)=∫ x : ext,T x.val ∂μ.comap Subtype.val
    rw [integral_subtype_comap hMeas T]
    exact (restrict_compl_singleton (μ:=μ) 0).symm ▸ rfl
  have H₂ : (∫ x : ext,(Q ∘ H) x ∂μ.comap Subtype.val)=
      ∫ q,Q q ∂μ.toSphere.prod (Measure.volumeIoiPow 2) :=
    Hmp.integral_comp (Homeomorph.measurableEmbedding _) Q
  let q := fun r : ℝ=>∫ ang : GraphUnitSphere,T (r • ang.val) ∂μ.toSphere
  have H₃ : (∫ r : GraphPositiveRay,q r.val ∂Measure.volumeIoiPow 2)=∫ r in Ioi (0:ℝ),r^2*q r := by
    have hPow : Measurable (fun r : GraphPositiveRay=>Real.toNNReal (r.val^2)) :=
      (measurable_subtype_coe.pow_const _).real_toNNReal
    unfold Measure.volumeIoiPow
    change (∫ r : GraphPositiveRay,q r.val ∂(Measure.comap Subtype.val volume).withDensity
      (fun r=>((Real.toNNReal (r.val^2) : NNReal) : ENNReal)))=_
    rw [integral_withDensity_eq_integral_smul hPow]
    rw [integral_subtype_comap measurableSet_Ioi (fun r : ℝ=>Real.toNNReal (r^2) • q r)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    change Real.toNNReal (r^2) • q r=r^2*q r
    simp only [NNReal.smul_def,Real.coe_toNNReal _ (sq_nonneg r),smul_eq_mul]
  calc
    _=(∫ x,T x ∂μ) := (integral_add_right_eq_self (μ:=volume) F a).symm
    _=∫ x : ext,(Q ∘ H) x ∂μ.comap Subtype.val := H₁
    _=∫ p,Q p ∂μ.toSphere.prod (Measure.volumeIoiPow 2) := H₂
    _=∫ r : GraphPositiveRay,q r.val ∂Measure.volumeIoiPow 2 := integral_prod_symm _ QI
    _=∫ r in Ioi (0:ℝ),r^2*q r := H₃
    _=_ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r _
      apply congrArg (fun x : ℝ=>r^2*x)
      apply integral_congr_ae
      exact Eventually.of_forall (fun ang=>by change F (r • (ang : SpaceModel)+a)=F (a+r • (ang : SpaceModel)); rw [add_comm a])

def actualMPClosedAnnulus (a : SpaceModel) (u v : ℝ) : Set SpaceModel :=
  {x | ‖x-a‖∈Icc u v}

theorem actual_MP_closed_annulus_is_compact (a : SpaceModel) (u v : ℝ) :
    IsCompact (actualMPClosedAnnulus a u v) := by
  apply (isCompact_closedBall a v).of_isClosed_subset
  · exact isClosed_Icc.preimage (continuous_id.sub continuous_const).norm
  · intro x hx
    rw [mem_closedBall,dist_eq_norm]
    exact hx.2

theorem actual_MP_true_annulus_integral
    (V : SpaceModel→ℝ) (a : SpaceModel) (u v : ℝ) (u0 : 0<u)
    (hV : ContinuousOn V (actualMPClosedAnnulus a u v)) :
    (∫ x in actualMPClosedAnnulus a u v,V x)=
      ∫ r in Icc u v,r^2*actualMPSphericalMean V a r := by
  let A := actualMPClosedAnnulus a u v
  have Am : MeasurableSet A := (actual_MP_closed_annulus_is_compact a u v).isClosed.measurableSet
  have VI : IntegrableOn V A volume := hV.integrableOn_compact (actual_MP_closed_annulus_is_compact a u v)
  have F : Integrable (A.indicator V) volume := (integrable_indicator_iff Am).mpr VI
  rw [←integral_indicator Am,actual_MP_Haar_polar_radial_first _ F a]
  have E : ∀ r∈Ioi (0:ℝ),
      r^2*(∫ ang : GraphUnitSphere,A.indicator V (actualMPGreenSpherePoint a r ang)
        ∂(volume : Measure SpaceModel).toSphere)=
      (Icc u v).indicator (fun t=>t^2*actualMPSphericalMean V a t) r := by
    intro r rp
    have R (ang : GraphUnitSphere) : ‖actualMPGreenSpherePoint a r ang-a‖=r := by
      rw [←dist_eq_norm,actual_MP_sphere_ray_dist,abs_of_pos rp]
    by_cases h : r∈Icc u v
    · have H : ∀ ang : GraphUnitSphere,actualMPGreenSpherePoint a r ang∈A := by
        intro ang
        change ‖actualMPGreenSpherePoint a r ang-a‖∈Icc u v
        rwa [R]
      simp only [indicator_of_mem h,indicator_of_mem (H _),actualMPSphericalMean]
    · have H : ∀ ang : GraphUnitSphere,actualMPGreenSpherePoint a r ang∉A := by
        intro ang
        change ‖actualMPGreenSpherePoint a r ang-a‖∉Icc u v
        rwa [R]
      simp only [indicator_of_notMem h,indicator_of_notMem (H _),integral_zero,mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi E,setIntegral_indicator measurableSet_Icc]
  rw [inter_eq_right.mpr (show Icc u v⊆Ioi (0:ℝ) from fun _ h=>u0.trans_le h.1)]

#print axioms actual_MP_Haar_polar_radial_first
#print axioms actual_MP_true_annulus_integral
end
end EMClassification.Tod3.Recovery
