import integration_tod3.RestActualExteriorDivergenceTest
import integration_tod3.RecoveryActualGreenShellLimit
import integration_tod3.RecoveryActualGreenCutoffBalance

/-! Exterior Stokes for the actual Euclidean spherical flux of a
locally divergence-free chart current. The proof uses two compactly
supported physical cutoff layers and shrinks only their thickness. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter MeasureTheory Metric Function Tod4 SpinClifford Recovery
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def restActualExteriorAnnulus (a b : ℝ) : Set SpaceModel :=
  (fun x : SpaceModel=>‖x‖) ⁻¹' Icc a b

def restActualExteriorOpen (R : ℝ) : Set SpaceModel := {x | R<‖x‖}

theorem rest_actual_exterior_Annulus_compact (a b : ℝ) :
    IsCompact (restActualExteriorAnnulus a b) := by
  apply (isCompact_closedBall (0:SpaceModel) b).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm)
  intro x hx
  exact mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.2)

theorem rest_actual_exterior_isOpen (R : ℝ) : IsOpen (restActualExteriorOpen R) :=
  isOpen_Ioi.preimage continuous_norm

def restActualExteriorRadialTest (a b : ℝ) : SpaceModel→ℝ :=
  actualMPDistanceCutoff 0 (actualMPRadialRise a b)

def restActualExteriorAngularAverage (J : Ix3→SpaceModel→ℝ) (a b : ℝ) : ℝ :=
  ∫ n : GraphUnitSphere,actualMPRadialAverage a b (fun r=>actualMPNormalSphereRead J 0 r n)
    ∂(volume : Measure SpaceModel).toSphere

def restActualExteriorAngularFlux (J : Ix3→SpaceModel→ℝ) (r : ℝ) : ℝ :=
  ∫ n : GraphUnitSphere,actualMPNormalSphereRead J 0 r n ∂(volume : Measure SpaceModel).toSphere

theorem rest_actual_exterior_shell_test_is_exact_angular_average
    (R a b : ℝ) (J : Ix3→SpaceModel→ℝ)
    (hA : R<a) (a0 : 0<a) (ab : a<b)
    (C : ∀ j,ContinuousOn (J j) (restActualExteriorOpen R)) :
    Integrable (actualMPCurrentTest J (restActualExteriorRadialTest a b)) volume ∧
    (∫ x,actualMPCurrentTest J (restActualExteriorRadialTest a b) x)=
      restActualExteriorAngularAverage J a b := by
  let χ := restActualExteriorRadialTest a b
  have E : ContDiff ℝ 1 χ := (actual_MP_distance_rise_smooth 0 a b a0 ab).of_le (by simp)
  have sub : restActualExteriorAnnulus a b⊆restActualExteriorOpen R :=
    fun _ hx=>hA.trans_le hx.1
  have Z (x : SpaceModel) (hx : x∉restActualExteriorAnnulus a b) : fderiv ℝ χ x=0 :=
    actual_MP_distance_rise_fderiv_off_closed_shell 0 x a b a0 ab
      (by change ‖x‖∉Icc a b at hx; rwa [sub_zero])
  have I := actual_MP_local_gradient_test_integrable _ _
    (rest_actual_exterior_isOpen R) (rest_actual_exterior_Annulus_compact a b) sub J χ E C Z
  refine ⟨I,?_⟩
  exact actual_MP_polar_radial_flux_test J 0 (actualMPRadialRise a b)
    (fun r _=>(actual_MP_rise_smooth a b).differentiable (by simp) r) I

theorem rest_actual_exterior_two_shell_difference_compact
    (a b c d : ℝ) (ab : a<b) (cd : c<d) :
    tsupport (fun x=>restActualExteriorRadialTest a b x-restActualExteriorRadialTest c d x)⊆
      restActualExteriorAnnulus (min a c) (max b d) := by
  apply closure_minimal _ (isClosed_Icc.preimage continuous_norm)
  intro x hx
  by_contra no
  change ¬(min a c≤‖x‖ ∧ ‖x‖≤max b d) at no
  rw [mem_support] at hx
  apply hx
  change actualMPRadialRise a b ‖x-(0:SpaceModel)‖-actualMPRadialRise c d ‖x-(0:SpaceModel)‖=0
  rw [sub_zero]
  by_cases h : ‖x‖<min a c
  · rw [actual_MP_rise_zero a b _ ab (h.le.trans (min_le_left _ _)),
      actual_MP_rise_zero c d _ cd (h.le.trans (min_le_right _ _)),sub_self]
  · have h' : max b d≤‖x‖ := (lt_of_not_ge (fun g=>no ⟨le_of_not_gt h,g⟩)).le
    rw [actual_MP_rise_one a b _ ab ((le_max_left _ _).trans h'),
      actual_MP_rise_one c d _ cd ((le_max_right _ _).trans h'),sub_self]

theorem rest_actual_two_exterior_shells_same_average
    (R a b c d : ℝ) (J : Ix3→SpaceModel→ℝ)
    (aR : R<a) (cR : R<c) (a0 : 0<a) (c0 : 0<c) (ab : a<b) (cd : c<d)
    (C : ∀ x∈restActualExteriorOpen R,∀ i,ContDiffAt ℝ 1 (J i) x)
    (div : ∀ x∈restActualExteriorOpen R,(∑ i : Ix3,normCutSpatialPartial (J i) x i)=0) :
    restActualExteriorAngularAverage J a b=restActualExteriorAngularAverage J c d := by
  let f := restActualExteriorRadialTest a b
  let g := restActualExteriorRadialTest c d
  have fs : ContDiff ℝ 1 f := (actual_MP_distance_rise_smooth 0 a b a0 ab).of_le (by simp)
  have gs : ContDiff ℝ 1 g := (actual_MP_distance_rise_smooth 0 c d c0 cd).of_le (by simp)
  have sub := rest_actual_exterior_two_shell_difference_compact a b c d ab cd
  have K : HasCompactSupport (fun x=>f x-g x) :=
    (rest_actual_exterior_Annulus_compact (min a c) (max b d)).of_isClosed_subset
      (isClosed_tsupport _) sub
  have inU : tsupport (fun x=>f x-g x)⊆restActualExteriorOpen R :=
    fun x hx=>(lt_min aR cR).trans_le (sub hx).1
  have W := rest_actual_exterior_divergence_free_compact_test _ (rest_actual_exterior_isOpen R)
    J (fun x=>f x-g x) (fs.sub gs) K inU C div
  have loc (i : Ix3) : ContinuousOn (J i) (restActualExteriorOpen R) :=
    fun x hx=>(C x hx i).continuousAt.continuousWithinAt
  obtain ⟨Fi,F⟩ := rest_actual_exterior_shell_test_is_exact_angular_average R a b J aR a0 ab loc
  obtain ⟨Gi,G⟩ := rest_actual_exterior_shell_test_is_exact_angular_average R c d J cR c0 cd loc
  have E (x : SpaceModel) : (∑ i : Ix3,normCutSpatialPartial (fun y=>f y-g y) x i*J i x)=
      actualMPCurrentTest J f x-actualMPCurrentTest J g x := by
    have L := ((fs.differentiable one_ne_zero x).hasFDerivAt.sub
      (gs.differentiable one_ne_zero x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y=>f y-g y) x=_ at L
    unfold actualMPCurrentTest normCutSpatialPartial
    rw [L]
    simp only [_root_.sub_apply,sub_mul,Finset.sum_sub_distrib]
  simp_rw [E] at W
  rw [integral_sub Fi Gi,F,G] at W
  exact sub_eq_zero.mp W

theorem rest_actual_exterior_angular_density_continuous_annulus
    (R a b : ℝ) (aR : R<a) (a0 : 0<a) (J : Ix3→SpaceModel→ℝ)
    (C : ∀ i,ContinuousOn (J i) (restActualExteriorOpen R)) :
    ContinuousOn (fun p : ℝ×GraphUnitSphere=>actualMPNormalSphereRead J 0 p.1 p.2)
      (Icc a b ×ˢ (univ : Set GraphUnitSphere)) := by
  let U := Icc a b ×ˢ (univ : Set GraphUnitSphere)
  let f := fun p : ℝ×GraphUnitSphere=>actualMPGreenSpherePoint 0 p.1 p.2
  have fc : Continuous f := continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
  have fU : MapsTo f U (restActualExteriorOpen R) := by
    intro p hp
    have r := actual_MP_sphere_ray_dist (0:SpaceModel) p.1 p.2
    rw [dist_zero_right,abs_of_pos (a0.trans_le hp.1.1)] at r
    change ‖f p‖=p.1 at r
    change R<‖f p‖
    rw [r]
    exact aR.trans_le hp.1.1
  let q := fun j (p : ℝ×GraphUnitSphere)=>J j (f p)*p.2.val j
  have qc (j : Ix3) : ContinuousOn (q j) U := by
    let L : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) j
    exact ((C j).comp fc.continuousOn fU).mul
      (L.continuous.comp (continuous_subtype_val.comp continuous_snd)).continuousOn
  exact (continuous_fst.pow 2).continuousOn.mul (continuousOn_finsetSum _ (fun j _=>qc j))

theorem rest_actual_exterior_angular_average_thin_limit
    (R r : ℝ) (rR : R<r) (r0 : 0<r) (J : Ix3→SpaceModel→ℝ)
    (C : ∀ i,ContinuousOn (J i) (restActualExteriorOpen R)) :
    Tendsto (fun n : ℕ=>restActualExteriorAngularAverage J r (r+((n:ℝ)+2)⁻¹))
      atTop (𝓝 (restActualExteriorAngularFlux J r)) := by
  have p (n : ℕ) : 0 < (n:ℝ)+2 := by positivity
  have one (n : ℕ) : ((n:ℝ)+2)⁻¹≤1 := by
    rw [inv_eq_one_div,div_le_iff₀ (p n),one_mul]
    linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have top : Tendsto (fun n : ℕ=>(n:ℝ)+2) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro x
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop x] with n h
    linarith
  have lim := tendsto_inv_atTop_zero.comp top
  apply Metric.tendsto_nhds.2
  intro ε ε0
  let Q := fun s a=>actualMPNormalSphereRead J 0 s a
  obtain ⟨δ,δ0,H⟩ := actual_MP_spherical_shell_limit_from_same_density Q r (r+1) r
    ⟨le_rfl,by linarith⟩ (rest_actual_exterior_angular_density_continuous_annulus R r (r+1) rR r0 J C) ε ε0
  filter_upwards [lim.eventually (Iio_mem_nhds δ0)] with n hn
  have j : r<r+((n:ℝ)+2)⁻¹ := lt_add_of_pos_right _ (inv_pos.mpr (p n))
  have b : r+((n:ℝ)+2)⁻¹≤r+1 := by linarith only [one n]
  rw [Real.dist_eq]
  apply H r _ r0 j le_rfl b
  intro s hs
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.1)]
  change ((n:ℝ)+2)⁻¹<δ at hn
  linarith only [hs.2,hn]

theorem rest_actual_exterior_same_angular_flux_of_closed_current
    (R a b : ℝ) (J : Ix3→SpaceModel→ℝ) (aR : R<a) (bR : R<b) (a0 : 0<a) (b0 : 0<b)
    (C : ∀ x∈restActualExteriorOpen R,∀ i,ContDiffAt ℝ 1 (J i) x)
    (div : ∀ x∈restActualExteriorOpen R,(∑ i : Ix3,normCutSpatialPartial (J i) x i)=0) :
    restActualExteriorAngularFlux J a=restActualExteriorAngularFlux J b := by
  have loc (i : Ix3) : ContinuousOn (J i) (restActualExteriorOpen R) :=
    fun x hx=>(C x hx i).continuousAt.continuousWithinAt
  have e (n : ℕ) : 0<((n:ℝ)+2)⁻¹ := by positivity
  have same (n : ℕ) := rest_actual_two_exterior_shells_same_average R a (a+((n:ℝ)+2)⁻¹)
    b (b+((n:ℝ)+2)⁻¹) J aR bR a0 b0 (lt_add_of_pos_right _ (e n)) (lt_add_of_pos_right _ (e n)) C div
  exact tendsto_nhds_unique ((rest_actual_exterior_angular_average_thin_limit R a aR a0 J loc).congr same)
    (rest_actual_exterior_angular_average_thin_limit R b bR b0 J loc)

#print axioms rest_actual_exterior_shell_test_is_exact_angular_average
#print axioms rest_actual_two_exterior_shells_same_average
#print axioms rest_actual_exterior_angular_average_thin_limit
#print axioms rest_actual_exterior_same_angular_flux_of_closed_current
end
end EMClassification.Tod3.RestHarmonic
