import TOD2_FORWARD_KN_ACTUAL_BOTH_GENUINE_ORIGINAL_PROJECTIVE_FIELDS_AND_THE_UNINTEGRATED_DIRAC_CURRENTS_HAVE_LITERAL_CLOCK_FREE_READS_ON_EVERY_PAIR_H833E976EDB_M107
import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_HORIZONTAL_SHIFT_COVECTOR_AND_SPATIAL_METRIC_ON_A_PHYSICAL_FINITE_FACE_HAVE_AN_EXACT_CLOCK_FREE_TWO_TANGENT_HF4EBA116D9_M100
import TOD2_FORWARD_KN_ACTUAL_ON_THE_WHOLE_RAW_COMMUNICATION_DOMAIN_THE_HORIZONTAL_TRANSFORM_IS_A_GENUINE_LORENTZ_METRIC_FROM_ONE_ORIGINAL_LAPSE_AND_THE_ACTUAL_CLOCK_OF_THE_LATER_SECTION_M87
import integration_tod3.RestActualNativeSpatialSectionPull

/-! In a true scaled end room the bounded primitive tensors are the
physical original Faraday pair and corrected Komar pair. On the same
final section, its genuine normalized clock annihilates its three graph
columns. Pay the two final horizontal flux forms and shift directly
from those primitive reads and a margin on the physical projective
denominator, without passing through an inverse Killing lapse. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 RestHarmonic SpinClifford StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse Recovery
open scoped Topology ContDiff Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000

local notation "E" => SpaceTimeModel

private theorem end_flux_ratio {x A p c : ℝ} (h : |x|≤A) (c₀ : 0<c) (cp : c≤p) :
    |x/p|≤A/c := by
  have pp : 0<p := c₀.trans_le cp
  rw [abs_div,abs_of_pos pp]
  exact (div_le_div_of_nonneg_right h pp.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans h) c₀ cp)

private theorem end_flux_mk (a b : ℝ) : ‖Complex.mk a b‖ ≤ |a|+|b| := by
  have R : Complex.mk a b = (a:ℂ)+(b:ℂ)*Complex.I := by
    apply Complex.ext <;> simp
  rw [R]
  simpa only [norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs] using
    (norm_add_le (a:ℂ) ((b:ℂ)*Complex.I))

/-- The budget is taken once for the entire late collar. Extend it to
any finite family of actual angular rooms by a single majorant for
their original tensors and graph columns. -/
def nativeEndHorizontalFluxBudget (A : ℝ) : ℝ :=
  let R := A+2*A^4
  let P := 2*A*R^2
  let K := 4*A^2*(P+8*A*(2*A*P))
  max (max K (P+2*(1+A)*K)) (2*A^3)

theorem native_end_horizontal_flux_budget_nonnegative (A : ℝ) (h : 0≤A) :
    0≤nativeEndHorizontalFluxBudget A := by
  unfold nativeEndHorizontalFluxBudget
  exact (show 0≤2*A^3 by positivity).trans (le_max_right _ _)

private theorem true_end_clockfree_rows (G : ChartBilinear) (T : E) (J : E→L[ℝ]E)
    (t u v : E) (F Fd K Kd : ChartBilinear) (U φ : ℂ) (A : ℝ) (A₀ : 0≤A)
    (tt : J t=T) (tb : ‖t‖≤A) (ub : ‖u‖≤A) (vb : ‖v‖≤A)
    (g : ∀a b, |G (J a) (J b)|≤A*‖a‖*‖b‖)
    (f : ∀a b, |F (J a) (J b)|≤A*‖a‖*‖b‖ ∧ |Fd (J a) (J b)|≤A*‖a‖*‖b‖)
    (k : ∀a b, |K (J a) (J b)|≤A*‖a‖*‖b‖ ∧ |Kd (J a) (J b)|≤A*‖a‖*‖b‖)
    (uq : ‖U‖≤A) (pq : ‖φ‖≤A) (uR : (1:ℝ)/4≤U.re) (qR : (1:ℝ)/2≤1+G T T) :
    let q := 1+G T T
    let r := knActualPhysicalClockFreeHorizontalFaceRank G T
    let Z₂ := -(star U/(2*U))*knActualComplexPhysicalTwoRead K Kd (r (J u)) (r (J v))
    let Z₁ := star U*knActualComplexPhysicalTwoRead F Fd (r (J u)) (r (J v))-φ*Z₂
    let Ω := -(2*Complex.normSq U/q)*(Z₂.re+(φ/U).re*Z₁.re+(φ/U).im*Z₁.im)
    let B := Z₂.im-(((-(1-U)/U).im)/2)*Ω
    |B|≤nativeEndHorizontalFluxBudget A ∧ |Ω|≤nativeEndHorizontalFluxBudget A ∧
      |G T (J u)/q|≤nativeEndHorizontalFluxBudget A := by
  intro q r Z₂ Z₁ Ω B
  let R := A+2*A^4
  let P := 2*A*R^2
  let O := 4*A^2*(P+8*A*(2*A*P))
  have Rp : 0≤R := by dsimp [R]; positivity
  have Pp : 0≤P := by dsimp [P]; positivity
  have shift (w : E) (b : ‖w‖≤A) : |G T (J w)/q|≤2*A^3 := by
    have g₀ : |G T (J w)|≤A^3 := by
      rw [←tt]
      calc
        _≤A*‖t‖*‖w‖ := g t w
        _≤(A*A)*A := mul_le_mul (mul_le_mul_of_nonneg_left tb A₀) b (norm_nonneg _) (mul_nonneg A₀ A₀)
        _=_ := by ring
    exact (end_flux_ratio g₀ (by norm_num : (0:ℝ)<1/2) qR).trans_eq (by ring)
  let W := fun w : E => w-(G T (J w)/q) • t
  have same (w : E) : r (J w)=J (W w) := by
    change J w+(-q⁻¹*G T (J w)) • T =J (w-(G T (J w)/q) • t)
    rw [map_sub,map_smul,tt,sub_eq_add_neg,←neg_smul]
    congr 1
    congr 1
    ring
  have wr (w : E) (b : ‖w‖≤A) : ‖W w‖≤R := by
    change ‖w-(G T (J w)/q) • t‖≤R
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    unfold R
    exact (add_le_add b (mul_le_mul (shift w b) tb (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have wu := wr u ub
  have wv := wr v vb
  have form (Q : ChartBilinear) (bound : ∀a b, |Q (J a) (J b)|≤A*‖a‖*‖b‖) :
      |Q (r (J u)) (r (J v))|≤A*R^2 := by
    rw [same,same]
    exact ((bound (W u) (W v)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left wu A₀) wv (norm_nonneg _) (mul_nonneg A₀ Rp))).trans_eq (by ring)
  have ff : ‖knActualComplexPhysicalTwoRead F Fd (r (J u)) (r (J v))‖≤P := by
    exact ((end_flux_mk _ _).trans (add_le_add (form F (fun a b=>(f a b).1))
      (form Fd (fun a b=>(f a b).2)))).trans_eq (by dsimp [P]; ring)
  have kk : ‖knActualComplexPhysicalTwoRead K Kd (r (J u)) (r (J v))‖≤P := by
    exact ((end_flux_mk _ _).trans (add_le_add (form K (fun a b=>(k a b).1))
      (form Kd (fun a b=>(k a b).2)))).trans_eq (by dsimp [P]; ring)
  have mU : (1:ℝ)/4≤‖U‖ := uR.trans ((le_abs_self _).trans (Complex.abs_re_le_norm U))
  have positiveU : 0<‖U‖ := (show (0:ℝ)<1/4 by norm_num).trans_le mU
  have half : ‖-(star U/(2*U))‖=(1:ℝ)/2 := by
    rw [norm_neg,norm_div,norm_star,norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
    field_simp [positiveU.ne']
  have z₂ : ‖Z₂‖≤P := by
    change ‖-(star U/(2*U))*knActualComplexPhysicalTwoRead K Kd (r (J u)) (r (J v))‖≤_
    rw [norm_mul,half]
    nlinarith only [kk,Pp]
  have z₁ : ‖Z₁‖≤2*A*P := by
    change ‖star U*knActualComplexPhysicalTwoRead F Fd (r (J u)) (r (J v))-φ*Z₂‖≤_
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_star]
    exact (add_le_add (mul_le_mul uq ff (norm_nonneg _) A₀)
      (mul_le_mul pq z₂ (norm_nonneg _) A₀)).trans_eq (by ring)
  have quarter {a B' : ℝ} (a₀ : 0≤a) (ab : a≤B') : a/‖U‖≤4*B' := by
    have p : a/‖U‖≤B'/((1:ℝ)/4) := by
      have o := end_flux_ratio (show |a|≤B' by rwa [abs_of_nonneg a₀])
        (by norm_num : (0:ℝ)<1/4) mU
      rwa [abs_of_nonneg (div_nonneg a₀ positiveU.le)] at o
    exact p.trans_eq (by ring)
  have pqU : ‖φ/U‖≤4*A := by
    rw [norm_div]; exact quarter (norm_nonneg _) pq
  have beta : |((-(1-U)/U).im)/2|≤2*(1+A) := by
    have t : ‖1-U‖≤1+A := (norm_sub_le (1:ℂ) U).trans
      (by simpa only [norm_one] using add_le_add_right uq (1:ℝ))
    have j : ‖(-(1-U))/U‖≤4*(1+A) := by
      rw [norm_div,norm_neg]
      exact quarter (norm_nonneg _) t
    rw [abs_div,show |(2:ℝ)|=2 by norm_num]
    exact (div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans j) (by norm_num)).trans_eq (by ring)
  have ν : |-(2*Complex.normSq U/q)|≤4*A^2 := by
    rw [abs_neg]
    have p : |2*Complex.normSq U|≤2*A^2 := by
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg _)), Complex.normSq_eq_norm_sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) uq 2) (by norm_num)
    exact (end_flux_ratio p (by norm_num : (0:ℝ)<1/2) qR).trans_eq (by ring)
  have vR : |(φ/U).re*Z₁.re|≤(4*A)*(2*A*P) := by
    rw [abs_mul]
    exact mul_le_mul ((Complex.abs_re_le_norm _).trans pqU) ((Complex.abs_re_le_norm _).trans z₁)
      (abs_nonneg _) (by positivity)
  have vI : |(φ/U).im*Z₁.im|≤(4*A)*(2*A*P) := by
    rw [abs_mul]
    exact mul_le_mul ((Complex.abs_im_le_norm _).trans pqU) ((Complex.abs_im_le_norm _).trans z₁)
      (abs_nonneg _) (by positivity)
  have pv : |Z₂.re+(φ/U).re*Z₁.re+(φ/U).im*Z₁.im|≤P+8*A*(2*A*P) :=
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((Complex.abs_re_le_norm _).trans z₂) vR)) vI)).trans_eq (by ring)
  have Ωv : |Ω|≤O := by
    change |-(2*Complex.normSq U/q)*(Z₂.re+(φ/U).re*Z₁.re+(φ/U).im*Z₁.im)|≤_
    rw [abs_mul]
    exact mul_le_mul ν pv (abs_nonneg _) (by positivity)
  have Bv : |B|≤P+2*(1+A)*O := by
    change |Z₂.im-(((-(1-U)/U).im)/2)*Ω|≤_
    refine (abs_sub _ _).trans (add_le_add ((Complex.abs_im_le_norm _).trans z₂) ?_)
    rw [abs_mul]
    exact mul_le_mul beta Ωv (abs_nonneg _) (by positivity)
  change |B|≤max (max O (P+2*(1+A)*O)) (2*A^3) ∧
    |Ω|≤max (max O (P+2*(1+A)*O)) (2*A^3) ∧
    |G T (J u)/q|≤max (max O (P+2*(1+A)*O)) (2*A^3)
  exact ⟨Bv.trans ((le_max_right O _).trans (le_max_left _ _)),
    Ωv.trans ((le_max_left O _).trans (le_max_left _ _)), (shift u ub).trans (le_max_right _ _)⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

set_option maxHeartbeats 1400000 in
theorem the_same_scaled_physical_room_and_its_real_final_graph_give_the_two_original_flux_forms_and_shift_with_one_uniform_budget
    (D : RestActualOriginalPhysicalEndReceipt H τ) (σ : Q→H.actualOutsideOpen) (phase : ℝ)
    (s : SpaceModel→M) (y : SpaceModel)
    (write : E→M) (z : E) (t : E) (V : Ix3→E) (A : ℝ) (A₀ : 0≤A) :
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    let x := s y
    let J : E→L[ℝ]E := mfderiv NativeSpaceTimeModel STModel write z
    let α := D.a⁻¹
    let H' := knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg : H'.outside=H.outside :=
      kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let o := knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let KR := knActualPhysicalCorrectedRealTwo H' o (fun u=>α*D.electric u) (fun u=>α*D.magnetic u)
    let KI := actualCorrectedTwistTwo H' o (fun u=>α*D.electric u) (fun u=>α*D.magnetic u)
    let F := actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos phase) (-Real.sin phase)
    let DF := actualOrientedDual D.orientation H.g F
    let U := (1-knActualRawPhysicalMarkedErnst H D x)/2
    let φ := Complex.mk (Real.cos phase) (Real.sin phase)*knActualOriginalCoulombPotentialAt H D x
    let g := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let pair := knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ phase
    let v : Ix3→E := fun i=>mfderiv NativeSpaceModel STModel s y (endUnitAxis i)
    (∀q,H.actualOrbitProjection (σ q)=q) → ContMDiff CutModel STModel ∞ σ →
    MDifferentiableAt NativeSpaceModel STModel s y → (∀ᶠ u in 𝓝 y,∃q,s u=(σ q).val) →
    write z=x → J t=α • H.T x → (∀i,J (V i)=v i) →
    ‖t‖≤A → (∀i,‖V i‖≤A) →
    (∀u w, |H.g x (J u) (J w)|≤A*‖u‖*‖w‖) →
    (∀u w, |F x (J u) (J w)|≤A*‖u‖*‖w‖ ∧ |DF x (J u) (J w)|≤A*‖u‖*‖w‖) →
    (∀u w, |KR x (J u) (J w)|≤A*‖u‖*‖w‖ ∧ |KI x (J u) (J w)|≤A*‖u‖*‖w‖) →
    ‖U‖≤A → ‖φ‖≤A → (1:ℝ)/4≤U.re →
    (1:ℝ)/2≤1+H.g x (α • H.T x) (α • H.T x) →
    (∀i j, |restMassActualNativeSpatialSectionPull s (fun u=>(pair u).2) y i j|≤nativeEndHorizontalFluxBudget A ∧
      |restMassActualNativeSpatialSectionPull s (fun u=>(pair u).1) y i j|≤nativeEndHorizontalFluxBudget A) ∧
    (∀i, |g x (α • H.T x) (v i)|≤nativeEndHorizontalFluxBudget A) := by
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  intro x J α H' reg o KR KI F DF U φ g pair v sec ss smooth actual place tJ vJ tb vb bg bf bk uA φA uRe dq
  let T : TVec x := α • H.T x
  let clock := actualRecoveryOriginalSectionClock H D σ
  let dt : E→L[ℝ]ℝ := mfderiv STModel RModel clock x
  obtain ⟨q,hq⟩ := actual.self_of_nhds
  have inside : x∈H.actualOutsideOpen := by
    change s y∈H.actualOutsideOpen
    rw [hq]
    exact (σ q).property
  let xx : H.actualOutsideOpen := ⟨x,inside⟩
  have zclock (q : Q) : clock (σ q).val=0 := by
    change actualRecoveryExtendDOC H 0 _ (σ q).val=_
    rw [actual_recovery_extended_DOC_read_on_its_physical_source H _ _ (σ q)]
    rw [sec,sub_self,mul_zero]
  have c : clock ∘ s =ᶠ[𝓝 y] (fun _ : SpaceModel => (0:ℝ)) := by
    filter_upwards [actual] with y' hy'
    obtain ⟨q',hq'⟩ := hy'
    change clock (s y')=0
    rw [hq',zclock]
  have cd : MDifferentiableAt STModel RModel clock x :=
    (kn_actual_the_original_clock_of_one_smooth_physical_section_is_smooth_on_the_whole_actual_DOC_before_choosing_an_orbit_chart H D σ ss xx).mdifferentiableAt (by simp)
  have zero : mfderiv NativeSpaceModel RModel (clock ∘ s) y=0 := by
    rw [mfderiv_eq_fderiv,c.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) y).fderiv]
    rfl
  have hor (i : Ix3) : dt (v i)=0 := by
    rw [mfderiv_comp y cd smooth] at zero
    exact congrArg (fun L : SpaceModel→L[ℝ]ℝ => L (endUnitAxis i)) zero
  have time : dt T=1 :=
    kn_actual_every_original_DOC_point_reads_the_section_clocks_native_differential_on_the_ADM_time_normalized_genuine_Killing_field_as_exactly_one_before_choosing_any_spatial_atlas H D σ xx ss
  have U₀ : U≠0 := by
    intro eu
    simp only [eu,Complex.zero_re] at uRe
    linarith
  have matrix (i j : Ix3) :=
    true_end_clockfree_rows (H.g x) T J t (V i) (V j) (F x) (DF x) (KR x) (KI x)
      U φ A A₀ tJ tb (vb i) (vb j) bg bf bk uA φA uRe dq
  have actualPair (i j : Ix3) :=
    kn_actual_the_full_original_horizontal_projective_pair_and_Dirac_currents_on_the_two_actual_spatial_tangents_of_any_section_are_exactly_the_clock_free_original_Faraday_and_Komar_values_with_the_true_marked_quotients H D σ phase x (v i) (v j) U₀ (hor i) (hor j)
  refine ⟨fun i j=>?_,fun i=>?_⟩
  · simp only [restMassActualNativeSpatialSectionPull, Matrix.of_apply]
    have M := matrix i j
    rw [vJ i,vJ j] at M
    exact ⟨(congrArg abs (actualPair i j).2.2.2).trans_le M.1,
      (congrArg abs (actualPair i j).2.2.1).trans_le M.2.1⟩
  · let δ := Complex.normSq (chiAngle U (Real.pi/2))
    have δ₀ : δ≠0 := by
      change Complex.normSq (chiAngle U (Real.pi/2))≠0
      rw [kn_sZero_actual_angle_uses_U]
      exact (Complex.normSq_pos.mpr U₀).ne'
    have q₀ : 1+H.g x T T≠0 := ((show (0:ℝ)<1/2 by norm_num).trans_le dq).ne'
    have sym : H.g x (v i) T=H.g x T (v i) := actualMetric_symmetry H.g H.lorentz x (v i) T
    have m : g x T (v i)=H.g x T (v i)/(1+H.g x T T) := by
      change knActualOriginalSectionTransformedMetricCLM (H.g x) T dt δ T (v i)=_
      exact (kn_actual_the_original_clock_free_finite_face_rank_simultaneously_gives_the_true_shift_covector_and_all_spatial_metric_entries_on_every_tangent_to_the_same_section_without_any_extension_of_its_four_dimensional_stationary_clock (H.g x) T dt δ δ₀ q₀ time (v i) (v i) (hor i) (hor i) sym).2.1
    change |g x T (v i)|≤_
    rw [m]
    have M := (matrix i i).2.2
    rw [vJ i] at M
    exact M

#print axioms native_end_horizontal_flux_budget_nonnegative
#print axioms the_same_scaled_physical_room_and_its_real_final_graph_give_the_two_original_flux_forms_and_shift_with_one_uniform_budget

end
end EMClassification.Tod3.C30RSeatFlux
