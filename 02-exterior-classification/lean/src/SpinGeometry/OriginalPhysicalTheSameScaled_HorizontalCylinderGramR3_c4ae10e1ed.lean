import C30RSeatSpin.OriginalPhysicalTheSameZeroTimeAngularStationaryColumnPreservesThePositiveThreeDimensionalCylinderUnderTheHorizontalTransformR2
import C30RSeatSpin.OriginalPhysicalTheTrueScaledKillingFieldAndWrittenMetricGiveItsOwnUniformOriginalStationaryNormRemainderR3
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! The normalized induced Gram is a continuous function of the actual
written old metric, original normalized stationary vector, three true
graph columns and original Ernst scalar. Its ordinary positive
projective denominator controls the whole limit in the same annulus.
This uses no limit of the stationary clock differential or of a
reciprocal Killing lapse. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 RestHarmonic SpinClifford StationaryTransform StationaryRicci ChartCovariance KNConverse Recovery
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "W" => SpaceModel

abbrev NativeOriginalEndGramParameters := Matrix Ix4 Ix4 ℝ × (E × ((Ix3→E) × ℂ))
local notation "R" => NativeOriginalEndGramParameters

def sameEndCylinderUseOriginalMatrix (p : R) : ChartBilinear := chartB (fun _=>p.1) 0

def sameEndCylinderOriginalNormGap (p : R) : ℝ :=
  1+sameEndCylinderUseOriginalMatrix p p.2.1 p.2.1

def nativeOriginalEndSameScaledGram (p : R) : Matrix Ix3 Ix3 ℝ :=
  let g := nativeOriginalEndCylinderRankForm (sameEndCylinderUseOriginalMatrix p) p.2.1 (Complex.normSq p.2.2.2)
  fun i j=>g (p.2.2.1 i) (p.2.2.1 j)

private theorem native_end_bilinear_value_continuous (u v : R→E) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun p=>sameEndCylinderUseOriginalMatrix p (u p) (v p)) := by
  unfold sameEndCylinderUseOriginalMatrix
  simp_rw [chartB_eval]
  have coef (i j : Ix4) : Continuous (fun p : R=>p.1 i j) := by
    have jC : Continuous (fun u : Ix4→ℝ=>u j) := continuous_apply j
    have iC : Continuous (fun G : Matrix Ix4 Ix4 ℝ=>G i) := continuous_apply i
    exact (jC.comp iC).comp continuous_fst
  exact continuous_finsetSum _ (fun i _=>continuous_finsetSum _ (fun j _=>
    (coef i j).mul (((axisRead i).continuous.comp hu).mul ((axisRead j).continuous.comp hv))))

theorem the_written_horizontal_matrix_is_continuous_in_its_same_native_primitives_where_the_original_rank_gap_is_positive :
    let S := {p : R | 0<sameEndCylinderOriginalNormGap p}
    IsOpen S ∧ ContinuousOn nativeOriginalEndSameScaledGram S := by
  intro S
  have tc : Continuous (fun p : R=>p.2.1) := continuous_fst.comp continuous_snd
  have pc (i : Ix3) : Continuous (fun p : R=>p.2.2.1 i) :=
    (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have q : Continuous sameEndCylinderOriginalNormGap := continuous_const.add (native_end_bilinear_value_continuous _ _ tc tc)
  have U : Continuous (fun p : R=>Complex.normSq p.2.2.2) := by
    simp_rw [Complex.normSq_eq_norm_sq]
    exact (continuous_norm.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).pow 2
  refine ⟨isOpen_lt continuous_const q,?_⟩
  apply continuousOn_pi.2
  intro i
  apply continuousOn_pi.2
  intro j
  simp only [nativeOriginalEndSameScaledGram,the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression]
  have cnum : Continuous (fun p : R=>(2:ℝ)+sameEndCylinderUseOriginalMatrix p p.2.1 p.2.1) :=
    continuous_const.add (native_end_bilinear_value_continuous _ _ tc tc)
  have cden : Continuous (fun p=>sameEndCylinderOriginalNormGap p ^ 2) := q.pow 2
  have c : ContinuousOn (fun p=>(2+sameEndCylinderUseOriginalMatrix p p.2.1 p.2.1)/sameEndCylinderOriginalNormGap p ^ 2) S :=
    cnum.continuousOn.div cden.continuousOn (fun p pp=>(pow_pos (show 0<sameEndCylinderOriginalNormGap p from pp) 2).ne')
  exact U.continuousOn.mul ((native_end_bilinear_value_continuous _ _ (pc i) (pc j)).continuousOn.sub
    ((c.mul (native_end_bilinear_value_continuous _ _ tc (pc i)).continuousOn).mul
      (native_end_bilinear_value_continuous _ _ tc (pc j)).continuousOn))

theorem the_same_compact_limit_transports_uniformly_through_its_open_continuous_physical_read
    {X I P Z : Type*} [TopologicalSpace X] [UniformSpace P] [UniformSpace Z]
    (K : Set X) (Kc : IsCompact K) (l : Filter I) (v : I→X→P) (v₀ : X→P)
    (c : ContinuousOn v₀ K) (h : TendstoUniformlyOn v v₀ l K)
    (S : Set P) (So : IsOpen S) (sub : MapsTo v₀ K S) (F : P→Z) (Fs : ContinuousOn F S) :
    TendstoUniformlyOn (fun n x=>F (v n x)) (fun x=>F (v₀ x)) l K := by
  intro V Vu
  obtain ⟨Ve,⟨Veu,Veo⟩,vsub⟩ := uniformity_hasBasis_open.mem_iff.1 Vu
  let A : Set (P×P) := S×ˢS
  let B : Set (P×P) := A∩(fun p=>(F p.1,F p.2)) ⁻¹' Ve
  have Ao : IsOpen A := So.prod So
  have cf : ContinuousOn (fun p : P×P=>F p.1) A := Fs.comp continuous_fst.continuousOn (fun _ hp=>hp.1)
  have cg : ContinuousOn (fun p : P×P=>F p.2) A := Fs.comp continuous_snd.continuousOn (fun _ hp=>hp.2)
  have Bo : IsOpen B := (cf.prodMk cg).isOpen_inter_preimage Ao Veo
  let diag := fun x=> (v₀ x,v₀ x)
  have dc : ContinuousOn diag K := c.prodMk c
  have dm : diag '' K⊆B := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨⟨sub hx,sub hx⟩,?_⟩
    change (F (v₀ x),F (v₀ x))∈Ve
    exact refl_mem_uniformity Veu
  obtain ⟨U,Uu,_,near⟩ := lebesgue_number_of_compact_open (Kc.image_of_continuousOn dc) Bo dm
  have hconst : TendstoUniformlyOn (fun _ : I=>v₀) v₀ l K :=
    fun W hW=>Filter.Eventually.of_forall (fun _ _ _=>refl_mem_uniformity hW)
  have he := tendsto_diag.eventually ((hconst.prodMk h) U Uu)
  filter_upwards [he] with n hn
  intro x hx
  have z := near (diag x) ⟨x,hx,rfl⟩ (hn x hx)
  exact vsub z.2

theorem the_same_compact_scaled_primitive_limit_and_its_actual_positive_original_spatial_plane_produce_the_uniform_positive_horizontal_cylinder_Gram
    {X I : Type*} [TopologicalSpace X] (K : Set X) (Kc : IsCompact K) (l : Filter I)
    (v : I→X→R) (v₀ : X→R) (h : I→X→Matrix Ix3 Ix3 ℝ)
    (vc : ContinuousOn v₀ K) (conv : TendstoUniformlyOn v v₀ l K)
    (read : ∀ᶠ n in l,EqOn (h n) (nativeOriginalEndSameScaledGram ∘ v n) K)
    (model : ∀x∈K,
      ∃ (L : W→L[ℝ]E) (Y : W),
        (v₀ x).2.1=L Y ∧ (∀i : Ix3,(v₀ x).2.2.1 i=L (endUnitAxis i)) ∧
        (v₀ x).2.2.2≠0 ∧
        (∀u w : W,sameEndCylinderUseOriginalMatrix (v₀ x) (L u) (L w)=sameEndCylinderUseOriginalMatrix (v₀ x) (L w) (L u)) ∧
        (∀u : W,u≠0→0<sameEndCylinderUseOriginalMatrix (v₀ x) (L u) (L u))) :
    let h₀ := nativeOriginalEndSameScaledGram ∘ v₀
    ContinuousOn h₀ K ∧ (∀x∈K,0<(h₀ x).det) ∧ TendstoUniformlyOn h h₀ l K := by
  intro h₀
  have sz := the_written_horizontal_matrix_is_continuous_in_its_same_native_primitives_where_the_original_rank_gap_is_positive
  obtain ⟨So,Sc⟩ := sz
  let S := {p : R | 0<sameEndCylinderOriginalNormGap p}
  have s (x : X) (hx : x∈K) : v₀ x∈S := by
    obtain ⟨L,Y,y,_,_,_,p⟩:=model x hx
    have atY : 0≤sameEndCylinderUseOriginalMatrix (v₀ x) (L Y) (L Y) := by
      by_cases e : Y=0
      · simp [e]
      · exact (p Y e).le
    change 0<1+sameEndCylinderUseOriginalMatrix (v₀ x) (v₀ x).2.1 (v₀ x).2.1
    rw [y]
    linarith
  refine ⟨Sc.comp vc s,?_,?_⟩
  · intro x hx
    obtain ⟨L,Y,y,j,u,sym,pos⟩ := model x hx
    have out := the_identical_positive_physical_spatial_end_plane_and_its_tangent_stationary_column_have_a_positive_horizontal_cylinder_with_the_exact_rank_one_lower_factor
      (sameEndCylinderUseOriginalMatrix (v₀ x)) L Y (Complex.normSq (v₀ x).2.2.2) (Complex.normSq_pos.mpr u) sym pos
    let G := nativeOriginalEndCylinderRankForm (sameEndCylinderUseOriginalMatrix (v₀ x)) (L Y) (Complex.normSq (v₀ x).2.2.2)
    have eq : h₀ x=(fun i j=>G (L (endUnitAxis i)) (L (endUnitAxis j))) := by
      ext i k
      change nativeOriginalEndCylinderRankForm (sameEndCylinderUseOriginalMatrix (v₀ x))
        (v₀ x).2.1 (Complex.normSq (v₀ x).2.2.2) ((v₀ x).2.2.1 i) ((v₀ x).2.2.1 k)=_
      rw [y,j i,j k]
    rw [eq]
    exact out.2.2
  · have cv := the_same_compact_limit_transports_uniformly_through_its_open_continuous_physical_read K Kc l v v₀ vc conv S So s nativeOriginalEndSameScaledGram Sc
    intro U Uu
    filter_upwards [cv U Uu,read] with n hₙ hh
    intro x hx
    rw [hh hx]
    exact hₙ x hx

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace W S] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

set_option maxHeartbeats 1100000 in
theorem the_same_actual_written_scaled_final_section_metric_is_its_original_native_clock_free_rank_Gram
    (D : RestActualOriginalPhysicalEndReceipt H τ) (σ : Q→H.actualOutsideOpen)
    (s : W→M) (y : W) (write : E→M) (z t : E) (V : Ix3→E) :
    letI : ChartedSpace W Q := H.actualOrbitChartedSpace
    let x := s y
    let J : E→L[ℝ]E := mfderiv NativeSpaceTimeModel STModel write z
    let T : E := D.a⁻¹ • H.T x
    let w : Ix3→E := fun i=>mfderiv NativeSpaceModel STModel s y (endUnitAxis i)
    let U := (1-knActualRawPhysicalMarkedErnst H D x)/2
    let p : R := (restMassActualNativeSpacetimeTensorPull write H.g z,t,V,U)
    (∀q,H.actualOrbitProjection (σ q)=q) → ContMDiff CutModel STModel ∞ σ →
    MDifferentiableAt NativeSpaceModel STModel s y →
    (∀ᶠ a in 𝓝 y,∃q,s a=(σ q).val) →
    write z=x → J t=T → (∀i,J (V i)=w i) →
    U≠0 → 1+H.g x T T≠0 →
    restMassActualNativeSpatialSectionPull s (knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ) y=
      nativeOriginalEndSameScaledGram p := by
  let _ : ChartedSpace W Q := H.actualOrbitChartedSpace
  intro x J T w U p sec ss sm onSection place Tread Vread U₀ q₀
  let dt : E→L[ℝ]ℝ := mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
  let δ := Complex.normSq (chiAngle U (Real.pi/2))
  have rz : δ=Complex.normSq U := by change Complex.normSq (chiAngle U (Real.pi/2))=_;rw [kn_sZero_actual_angle_uses_U]
  have dz : δ≠0 := rz ▸ (Complex.normSq_pos.mpr U₀).ne'
  obtain ⟨q,qy⟩ := onSection.self_of_nhds
  have inx : x∈H.actualOutsideOpen := by change s y∈H.actualOutsideOpen;rw [qy];exact (σ q).property
  let xx : H.actualOutsideOpen := ⟨x,inx⟩
  let clock := actualRecoveryOriginalSectionClock H D σ
  have zero(q : Q) : clock (σ q).val=0 := by
    change actualRecoveryExtendDOC H 0 _ (σ q).val=_
    rw [actual_recovery_extended_DOC_read_on_its_physical_source H _ _ (σ q),sec,sub_self,mul_zero]
  have cst : clock ∘ s =ᶠ[𝓝 y] (fun _ : W=>(0:ℝ)) := by
    filter_upwards [onSection] with a ha
    obtain ⟨q,hq⟩ := ha
    change clock (s a)=_
    rw [hq,zero]
  have cs : MDifferentiableAt STModel RModel clock x :=
    (kn_actual_the_original_clock_of_one_smooth_physical_section_is_smooth_on_the_whole_actual_DOC_before_choosing_an_orbit_chart H D σ ss xx).mdifferentiableAt (by simp)
  have raw : mfderiv NativeSpaceModel RModel (clock∘s) y=0 := by
    rw [mfderiv_eq_fderiv,cst.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) y).fderiv]
    rfl
  have zt (i : Ix3) : dt (w i)=0 := by
    rw [mfderiv_comp y cs sm] at raw
    exact congrArg (fun L : W→L[ℝ]ℝ=> L (endUnitAxis i)) raw
  have t1 : dt T=1 :=
    kn_actual_every_original_DOC_point_reads_the_section_clocks_native_differential_on_the_ADM_time_normalized_genuine_Killing_field_as_exactly_one_before_choosing_any_spatial_atlas H D σ xx ss
  have gp (u v : E) : sameEndCylinderUseOriginalMatrix p u v=H.g x (J u) (J v) := by
    have h := the_native_spacetime_tensor_written_with_the_actual_event_differential_reads_every_pair_of_tangent_columns write H.g z u v
    change chartB (restMassActualNativeSpacetimeTensorPull write H.g) z u v=H.g (write z) (J u) (J v) at h
    rw [place] at h
    apply Eq.trans _ h
    change chartB (fun _=>restMassActualNativeSpacetimeTensorPull write H.g z) 0 u v=_
    rw [chartB_eval,chartB_eval]
  ext i j
  have sym : H.g x (w i) T=H.g x T (w i) := actualMetric_symmetry H.g H.lorentz x (w i) T
  have exactG := (kn_actual_the_original_clock_free_finite_face_rank_simultaneously_gives_the_true_shift_covector_and_all_spatial_metric_entries_on_every_tangent_to_the_same_section_without_any_extension_of_its_four_dimensional_stationary_clock (H.g x) T dt δ dz q₀ t1 (w i) (w j) (zt i) (zt j) sym).2.2
  change knActualOriginalSectionTransformedMetricCLM (H.g x) T dt δ (w i) (w j)=
    nativeOriginalEndCylinderRankForm (sameEndCylinderUseOriginalMatrix p) t (Complex.normSq U) (V i) (V j)
  rw [exactG,the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression,rz]
  simp only [gp,Tread,Vread] <;> rfl

#print axioms the_same_actual_written_scaled_final_section_metric_is_its_original_native_clock_free_rank_Gram
#print axioms the_written_horizontal_matrix_is_continuous_in_its_same_native_primitives_where_the_original_rank_gap_is_positive
#print axioms the_same_compact_scaled_primitive_limit_and_its_actual_positive_original_spatial_plane_produce_the_uniform_positive_horizontal_cylinder_Gram

end
end EMClassification.Tod3.C30RSeatFlux
