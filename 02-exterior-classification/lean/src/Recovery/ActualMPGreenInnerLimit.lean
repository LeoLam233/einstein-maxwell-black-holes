import integration_tod3.RecoveryActualMPGreenOuterConstant
import integration_tod3.RecoveryActualGreenPoleLimit
import Mathlib.Analysis.Calculus.MeanValue

/-! Genuine physical Green density on a small sphere whose center
differs from the pole of the test kernel. The first term pairs
uniform kernel convergence with a bounded signed total variation;
the other term uses the true nonnegative spherical mean. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Metric Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_MP_Green_current_pointwise_split
    (G V : SpaceModel→ℝ) (a : SpaceModel) (r : ℝ) (ang : GraphUnitSphere) :
    actualMPNormalSphereRead (actualMPWrittenGreenCurrent G V) a r ang =
      G (actualMPGreenSpherePoint a r ang)*(r^2*fderiv ℝ V (actualMPGreenSpherePoint a r ang) ang.val)-
      V (actualMPGreenSpherePoint a r ang)*(r^2*fderiv ℝ G (actualMPGreenSpherePoint a r ang) ang.val) := by
  unfold actualMPNormalSphereRead
  simp only [actualMPWrittenGreenCurrent,sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum,
    actual_MP_cartesian_radial_derivative]
  ring

theorem actual_MP_kernel_on_true_closed_inner_ball
    (a b : SpaceModel) (δ : ℝ) (δ0 : 0<δ) (hd : δ < dist b a) :
    ∃ K : ℝ,0<K ∧ ∀ y∈closedBall b δ,
      ‖fderiv ℝ (actualMPGreenKernel a) y‖≤K ∧
      |actualMPGreenKernel a y-actualMPGreenKernel a b|≤K*‖y-b‖ := by
  let G := actualMPGreenKernel a
  have ne (y : SpaceModel) (hy : y∈closedBall b δ) : y≠a := by
    intro e
    have b' : dist y b≤δ := hy
    rw [e,dist_comm a b] at b'
    exact (not_le.mpr hd) b'
  have D (y : SpaceModel) (hy : y∈closedBall b δ) : ContDiffAt ℝ 2 G y :=
    (actual_MP_kernel_local_contDiff a y (ne y hy)).of_le (by simp)
  have C : ContinuousOn (fderiv ℝ G) (closedBall b δ) :=
    fun y hy=>((D y hy).fderiv_right (m:=0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨L,hL⟩ := ((isCompact_closedBall b δ).image_of_continuousOn C).isBounded.exists_norm_le
  let K := max L 0+1
  have p : 0<K := by unfold K; linarith only [le_max_right L 0]
  have hD (y : SpaceModel) (hy : y∈closedBall b δ) : ‖fderiv ℝ G y‖≤K :=
    (hL _ ⟨y,hy,rfl⟩).trans (by unfold K; linarith only [le_max_left L 0])
  refine ⟨K,p,fun y hy=>⟨hD y hy,?_⟩⟩
  have H := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz=>(D z hz).differentiableAt (by norm_num)) hD (convex_closedBall b δ)
    (mem_closedBall_self δ0.le) hy
  simpa only [Real.norm_eq_abs] using H

theorem actual_MP_inner_green_face_limit_same_potential
    (V : SpaceModel→ℝ) (O : Set SpaceModel) (Oo : IsOpen O)
    (Vc : ContDiffOn ℝ 1 V O) (V0 : ∀ x∈O,0≤V x)
    (a b : SpaceModel) (δ : ℝ) (δ0 : 0<δ) (hd : δ < dist b a)
    (u : ℕ→ℝ) (u0 : ∀ n,0<u n) (ud : ∀ n,u n≤δ)
    (ul : Tendsto u atTop (𝓝 0))
    (inO : ∀ (n : ℕ) (ang : GraphUnitSphere),actualMPGreenSpherePoint b (u n) ang∈O)
    (c A B M : ℝ)
    (flux : ∀ n,actualMPOuterRadialFlux V b (u n)=c)
    (mean : ∀ n,actualMPSphericalMean V b (u n)=A+B/u n)
    (grad : ∀ n (ang : GraphUnitSphere),
      ‖fderiv ℝ V (actualMPGreenSpherePoint b (u n) ang)‖≤M/(u n)^2) :
    Tendsto (fun n=>actual_MP_spherical_flux (actualMPWrittenGreenCurrent (actualMPGreenKernel a) V) b (u n))
      atTop (𝓝 (actualMPGreenKernel a b*c)) := by
  let G := actualMPGreenKernel a
  let μ := (volume : Measure SpaceModel).toSphere
  let X := fun n ang=>actualMPGreenSpherePoint b (u n) ang
  let P := fun n ang=>(u n)^2*fderiv ℝ V (X n ang) ang.val
  let Q := fun n (ang : GraphUnitSphere)=>(u n)^2*fderiv ℝ G (X n ang) ang.val
  let W := fun n ang=>V (X n ang)
  let Kf := fun n ang=>G (X n ang)
  obtain ⟨L,L0,KL⟩ := actual_MP_kernel_on_true_closed_inner_ball a b δ δ0 hd
  have rad (n : ℕ) (ang : GraphUnitSphere) : ‖X n ang-b‖=u n := by
    rw [←dist_eq_norm]
    exact (actual_MP_sphere_ray_dist b (u n) ang).trans (abs_of_pos (u0 n))
  have cut (n : ℕ) (ang : GraphUnitSphere) : X n ang∈closedBall b δ := by
    rw [mem_closedBall,dist_eq_norm,rad]
    exact ud n
  have gcut (n : ℕ) (ang : GraphUnitSphere) : X n ang∈({a}ᶜ : Set SpaceModel) := by
    change X n ang≠a
    intro e
    have f := rad n ang
    rw [e,←dist_eq_norm,dist_comm a b] at f
    linarith only [f,ud n,hd]
  have Gc : ContDiffOn ℝ 1 G ({a}ᶜ : Set SpaceModel) := fun y hy=>
    ((actual_MP_kernel_local_contDiff a y hy).of_le (by simp)).contDiffWithinAt
  have WV (n : ℕ) := actual_MP_sphere_traces_of_local_field V O Oo Vc b (u n) (inO n)
  have WG (n : ℕ) := actual_MP_sphere_traces_of_local_field G _
    isClosed_singleton.isOpen_compl Gc b (u n) (gcut n)
  have int (f : GraphUnitSphere→ℝ) (hf : Continuous f) : Integrable f μ :=
    actual_MP_any_continuous_true_sphere_trace_integrable f hf
  have Pi (n : ℕ) : Integrable (P n) μ := (int _ (WV n).2).const_mul _
  have Ki (n : ℕ) : AEStronglyMeasurable (Kf n) μ := (WG n).1.aestronglyMeasurable
  have Qi (n : ℕ) : Continuous (Q n) := continuous_const.mul (WG n).2
  have pp (n : ℕ) (ang : GraphUnitSphere) : |P n ang|≤M := by
    have S := ((fderiv ℝ V (X n ang)).le_opNorm ang.val).trans
      (mul_le_mul_of_nonneg_right (grad n ang) (norm_nonneg _))
    rw [actual_MP_sphere_ray_unit,mul_one,Real.norm_eq_abs] at S
    unfold P
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    convert mul_le_mul_of_nonneg_left S (sq_nonneg (u n)) using 1
    field_simp [(u0 n).ne']
  have pt (n : ℕ) : (∫ ang,|P n ang| ∂μ)≤4*Real.pi*M := by
    refine (integral_mono_ae (Pi n).abs (integrable_const _) (Eventually.of_forall (pp n))).trans_eq ?_
    rw [integral_const,actualNewton_sphere_area,smul_eq_mul]
  have fc (n : ℕ) : (∫ ang,P n ang ∂μ)=c := flux n
  have KG (n : ℕ) (ang : GraphUnitSphere) : |Kf n ang-G b|≤L*(u n) := by
    simpa only [Kf,rad] using (KL _ (cut n ang)).2
  have η : Tendsto (fun n=>L*u n) atTop (𝓝 0) := by simpa only [mul_zero] using ul.const_mul L
  have A₁ := actual_inner_green_pair_limit (fun _=>μ) Kf P (G b) c (4*Real.pi*M)
    (fun n=>L*u n) Ki Pi fc pt (fun n=>Eventually.of_forall (KG n))
    (fun n=>mul_nonneg L0.le (u0 n).le) η
  have Wp (n : ℕ) (ang : GraphUnitSphere) : 0≤W n ang := V0 _ (inO n ang)
  have qP (n : ℕ) (ang : GraphUnitSphere) : |Q n ang|≤(u n)^2*L := by
    have k := ((fderiv ℝ G (X n ang)).le_opNorm ang.val).trans
      (mul_le_mul_of_nonneg_right (KL _ (cut n ang)).1 (norm_nonneg _))
    rw [actual_MP_sphere_ray_unit,mul_one,Real.norm_eq_abs] at k
    unfold Q
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left k (sq_nonneg _)
  let S := fun n ang=>W n ang*Q n ang
  have SI (n : ℕ) : Integrable (S n) μ := int _ ((WV n).1.mul (Qi n))
  have bound (n : ℕ) : |∫ ang,S n ang ∂μ|≤L*(A*(u n)^2+B*u n) := by
    have E : (∫ ang,((u n)^2*L)*W n ang ∂μ)=L*(A*(u n)^2+B*u n) := by
      rw [integral_const_mul]
      change (u n)^2*L*actualMPSphericalMean V b (u n)=_
      rw [mean]
      field_simp [(u0 n).ne']
    calc
      _≤∫ ang,|S n ang| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=μ) (S n)
      _≤∫ ang,((u n)^2*L)*W n ang ∂μ :=
        integral_mono_ae (SI n).abs ((int _ (WV n).1).const_mul _) (Eventually.of_forall (fun ang=>by
          change |W n ang*Q n ang|≤(u n)^2*L*W n ang
          rw [abs_mul,abs_of_nonneg (Wp n ang),mul_comm ((u n)^2*L)]
          exact mul_le_mul_of_nonneg_left (qP n ang) (Wp n ang)))
      _=_ := E
  have bd : Tendsto (fun n=>L*(A*(u n)^2+B*u n)) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,add_zero] using
      (((ul.pow 2).const_mul A).add (ul.const_mul B)).const_mul L
  have A₂ : Tendsto (fun n=>∫ ang,S n ang ∂μ) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [bd.eventually (Iio_mem_nhds ep)] with n h
    rw [Real.dist_eq,sub_zero]
    exact (bound n).trans_lt h
  have eq (n : ℕ) : actual_MP_spherical_flux (actualMPWrittenGreenCurrent G V) b (u n)=
      (∫ ang,Kf n ang*P n ang ∂μ)-(∫ ang,S n ang ∂μ) := by
    have fi : Integrable (fun ang => Kf n ang*P n ang) μ :=
      int _ ((WG n).1.mul (continuous_const.mul (WV n).2))
    rw [←integral_sub fi (SI n)]
    apply integral_congr_ae
    exact Eventually.of_forall (fun ang=>actual_MP_Green_current_pointwise_split G V b (u n) ang)
  simpa only [←eq,sub_zero] using A₁.sub A₂

#print axioms actual_MP_Green_current_pointwise_split
#print axioms actual_MP_kernel_on_true_closed_inner_ball
#print axioms actual_MP_inner_green_face_limit_same_potential
end
end EMClassification.Tod3.Recovery

