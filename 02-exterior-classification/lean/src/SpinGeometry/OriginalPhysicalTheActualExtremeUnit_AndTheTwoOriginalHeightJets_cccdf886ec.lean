import C30RSeatSpin.OriginalPhysicalTheTrueFixedAlphaDiracSlabSelectsBothCompactBuffersInItsOwnActualAngularChartR2
import C30RSeatSpin.OriginalPhysicalTheSameFixedAlphaAmbientMetricOwnsBothItsTrueTwoJetPricesAndItsLiteralLorentzianUniformLimit
import C30RSeatSpin.OriginalPhysicalTheTrueFixedAngleRechartKeepsTheSameZeroTimePositiveCylindricalGramAndItsOriginalDirectionsR2
import C30RSeatSpin.OriginalPhysicalTheActualExtremeFinalGraphsGetTheirUniformScalarFromTheirTimelikeLimitAndTheSameTwoHeightJets

/-! The measured extreme-end unit slab receives its actual uniform
curvature constant from its true height and the unchanged original
ADM-gauged fields. Both compact buffers are chosen inside the same
registered physical angular chart. The original corotating limit
supplies the actual zero-time determinant; the same angular change
writes the physical final section, with no supplied curvature bound,
graph pressure, alternate metric or separate limiting section. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 RestHarmonic C30RSeatEnds SpinClifford Recovery StationaryRicci ChartCovariance StationaryTransform
open scoped Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "W" => SpaceModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)

variable {M S C : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace W S] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
  [TopologicalSpace C] [ChartedSpace Y C] [IsManifold PC ∞ C]
local notation "Q" => OrbitSpace H.flow H.outside

private theorem same_original_clock_free_written_ambient_is_symmetric
    (write : E→M) (t : E→E) (U : E→ℂ) (z : E) :
    (actualOriginalEndClockFreeWrittenAmbient (restMassActualNativeSpacetimeTensorPull write H.g) t U z).transpose=
      actualOriginalEndClockFreeWrittenAmbient (restMassActualNativeSpacetimeTensorPull write H.g) t U z := by
  let G := restMassActualNativeSpacetimeTensorPull write H.g
  let R := chartB G z
  have sym (u v : E) : R u v=R v u := by
    change chartB G z u v=chartB G z v u
    rw [the_native_spacetime_tensor_written_with_the_actual_event_differential_reads_every_pair_of_tangent_columns write H.g z u v,
      the_native_spacetime_tensor_written_with_the_actual_event_differential_reads_every_pair_of_tangent_columns write H.g z v u]
    exact actualMetric_symmetry H.g H.lorentz _ _ _
  ext i j
  change nativeOriginalEndCylinderRankForm R (t z) (Complex.normSq (U z)) (eAxis j) (eAxis i)=
    nativeOriginalEndCylinderRankForm R (t z) (Complex.normSq (U z)) (eAxis i) (eAxis j)
  rw [the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression,
    the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression,
    sym (eAxis j) (eAxis i)]
  ring

set_option maxHeartbeats 11000000 in
theorem the_same_actual_fixed_alpha_unit_slab_has_its_true_uniform_intrinsic_curvature_from_its_actual_negative_time_leg_and_the_two_original_height_jets
    {I : Type*} (l : Filter I)
    (D : RestActualOriginalPhysicalEndReceipt H τ) (σ : Q→H.actualOutsideOpen)
    (i : C) (Φ : C×ℝ→C)
    (sm : ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)
    (zero : ∀y,Φ (y,0)=y) (grp : ∀y a b,Φ (y,a+b)=Φ (Φ (y,a),b))
    (K Kplus : Set Y) (Kc : IsCompact K) (Kpc : IsCompact Kplus)
    (buf : K⊆interior Kplus) (chi : Kplus⊆(chartAt Y i).target)
    (write : I→E→M) (t : I→E→E) (s : I→W→M) (u : I→W→ℝ)
    (V : Set E) (Vo : IsOpen V)
    (P₀ : E→OriginalEndRankPrimitiveTuple) (P0c : ContinuousOn P₀ V)
    (L : ℝ) (Ln : 0≤L) :
    letI : ChartedSpace W Q := H.actualOrbitChartedSpace
    let W₀ := originalCylinderAxisCL ⁻¹' (Icc (Real.exp (-1)) 1×ˢK)
    let U₀ := originalCylinderAxisCL ⁻¹' (Ioo (Real.exp (-1)/2) 2×ˢinterior Kplus)
    let S₀ := originalNativeAllTimeRadiusAngle ⁻¹' (Icc (Real.exp (-1)/2) 2×ˢKplus)
    let z₀ := actualGraphTiltedRepackImmersion (fun _=>0)
    let f := actualFixedAlphaOriginalNativeTurn i Φ (-1)
    let b := actualFixedAlphaOriginalNativeTurn i Φ 1
    let im := fun n=>actualGraphTiltedRepackImmersion (u n)
    let U := fun n z=>(1-knActualRawPhysicalMarkedErnst H D (write n z))/2
    let G := fun n=>restMassActualNativeSpacetimeTensorPull (write n) H.g
    let P := fun n z=>(G n z,t n z,U n z)
    let old := fun n=>actualOriginalEndClockFreeWrittenAmbient (G n) (t n) (U n)
    let h := fun n=>restMassActualNativeSpatialSectionPull (s n) (knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ)
    S₀⊆V → (∀q,H.actualOrbitProjection (σ q)=q) → ContMDiff CutModel STModel ∞ σ →
    (∀n,ContMDiffOn NativeSpaceTimeModel STModel ∞ (write n) V) →
    (∀n,∀z∈V,mfderiv NativeSpaceTimeModel STModel (write n) z (t n z)=D.a⁻¹ • H.T (write n z)) →
    (∀n i j,ContDiffOn ℝ ∞ (fun z=>old n z i j) V) →
    (∀Kβ : Set E,IsCompact Kβ→Kβ⊆S₀→∃J≥0,∀n,∀z∈Kβ,∀i j,let g:=fun w=>old n w i j;
        |g z|≤J ∧ ‖fderiv ℝ g z‖≤J ∧ ‖fderiv ℝ (fderiv ℝ g) z‖≤J) →
    TendstoUniformlyOn P P₀ l S₀ →
    (∀x∈S₀,(P₀ x).1.transpose=(P₀ x).1 ∧ (P₀ x).1.det<0 ∧
      0<actualOriginalAmbientRankGap (P₀ x) ∧ (P₀ x).2.2≠0) →
    (∀x∈U₀,∃(γ : Y→L[ℝ]Y→L[ℝ]ℝ) (γ₀ : ℝ) (drift y₀ : Y),
      0<γ₀ ∧ 0<actualEndFixedAlphaRadius x ∧
      (∀u v,γ u v=γ v u) ∧ (∀u,u≠0→0<γ u u) ∧
      (P₀ (z₀ x)).2.1=originalChargedFixedAlphaPhaseLinear (0,0,y₀) ∧
      (∀j k : Ix4,(P₀ (z₀ x)).1 j k=actualNHDegenerateStaticTimeModel γ γ₀ (actualEndFixedAlphaRadius x) drift
        (originalLinearPhaseReading (eAxis j)) (originalLinearPhaseReading (eAxis k)))) →
    (∀x∈U₀,actualCoordinatePull f (actualOriginalAmbientRankPrimitives ∘ P₀) (z₀ x) 0 0<0) →
    TendstoUniformlyOn u (fun _=>0) l U₀ →
    TendstoUniformlyOn (fun n=>fderiv ℝ (u n)) (fun _=>0) l U₀ →
    (∀ᶠ n in l,∀z∈S₀,U n z≠0 ∧ 1+H.g (write n z) (D.a⁻¹ • H.T (write n z)) (D.a⁻¹ • H.T (write n z))≠0) →
    (∀ᶠ n in l,ContDiffOn ℝ ∞ (u n) U₀ ∧ ContMDiffOn NativeSpaceModel STModel ∞ (s n) U₀ ∧
      EqOn (s n) ((write n ∘ f) ∘ im n) U₀ ∧
      (∀x∈U₀,∃q,s n x=(σ q).val) ∧
      (∀x∈U₀,∀v : Tangent,v≠0→0<spinPhysicalQuadratic (h n x) v) ∧
      (∀x∈U₀,∀i,let p:=fun y=>normCutSpatialPartial (u n) y i;
        |p x|≤L ∧ ∀j,|normCutSpatialPartial p x j|≤L)) →
    ∃A≥0,∀ᶠ n in l,∀x∈W₀,|actualNativeFullScalarCurvature (h n) x|≤A := by
  letI : ChartedSpace W Q := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  intro W₀ U₀ S₀ z₀ f b im U G P old h sV sec sig ws tr olds jprice plim plor model timeNeg vc dc den physical
  obtain ⟨K₃,B₄,kc,Wk,Ku,bc,visit,Ba,_,Bc,Bs⟩ :=
    the_actual_fixed_alpha_unit_slab_creates_its_own_nested_compact_spatial_and_ambient_buffers_in_one_true_physical_angular_room
      i Φ sm zero grp K Kplus Kc Kpc buf chi
  obtain ⟨J,Jn,jread⟩ := jprice (f '' B₄) Bc Bs
  let Oa := actualOriginalFixedAlphaPhaseEquiv.symm ⁻¹' actualFixedAlphaOriginalPhaseWindow i Φ (-1)
  let Ob := actualOriginalFixedAlphaPhaseEquiv.symm ⁻¹' actualFixedAlphaOriginalPhaseWindow i Φ 1
  obtain ⟨oa,ob,fa,fb,fo,bo,lb,rf,_⟩ :=
    the_original_fixed_alpha_room_has_two_actual_smooth_directions_which_move_only_its_own_physical_angle i Φ (-1) sm zero grp
  simp only [neg_neg] at ob fb fo bo lb rf
  let A' := Oa ∩ f ⁻¹' V
  let V' := Ob ∩ V
  have Ao : IsOpen A' := fa.continuousOn.isOpen_inter_preimage oa Vo
  have V'o : IsOpen V' := ob.inter Vo
  have BA : B₄⊆A' := fun x hx=>⟨Ba hx,sV (Bs ⟨x,hx,rfl⟩)⟩
  have map : MapsTo f A' V' := fun x hx=>⟨fo hx.1,hx.2⟩
  have bmap : MapsTo b V' A' := by
    intro y hy
    have id : f (b y)=y := rf hy.1
    refine ⟨bo hy.1,?_⟩
    change f (b y)∈V
    rw [id]
    exact hy.2
  have lInv : LeftInvOn b f A' := fun _ hx=>lb hx.1
  have rInv : LeftInvOn f b V' := fun _ hx=>rf hx.1
  let A₀ := actualCoordinatePull f (actualOriginalAmbientRankPrimitives ∘ P₀)
  let writeα := fun n=>write n ∘ f
  let tα := fun n z=>fderiv ℝ b (f z) (t n (f z))
  let Gα := fun n=>actualOriginalEndClockFreeWrittenAmbient (restMassActualNativeSpacetimeTensorPull (writeα n) H.g)
    (tα n) (U n ∘ f)
  obtain ⟨Tα,reg,A₀c,neg,conv,B,Bn,bprice⟩ :=
    the_original_physical_fixed_alpha_metric_has_the_same_uniform_two_jets_and_lorentzian_limit_from_its_unchanged_ADM_primitives
      l D B₄ A' V' bc BA Ao V'o f b (fa.mono inter_subset_left) (fb.mono inter_subset_left) map bmap lInv rInv
      write t (fun n=>(ws n).mono inter_subset_right) (fun n z hz=>tr n z hz.2) P₀ (P0c.mono (Bs.trans sV))
      (fun x hx=>plor x (Bs hx)) (plim.mono Bs)
      (fun n j k=>(olds n j k).mono inter_subset_right) ⟨J,Jn,jread⟩
  have chart (x : W) (hx : x∈K₃) : actualEndFixedAlphaDirection x∈(chartAt Y i).target :=
    chi (interior_subset (Ku hx).2)
  have pos₀ : ∀x∈K₃,0<(c30rTod5NativeScaledInducedMetric A₀ (fun _=>0) x).det := by
    intro x hx
    obtain ⟨Gm,γ₀,drift,y₀,γp,rp,rs,ps,Tr,Gr⟩:=model x (Ku hx)
    obtain ⟨atZero,_,_⟩ :=
      the_true_fixed_alpha_change_fixes_the_actual_zero_height_cylinder_and_all_its_original_three_physical_columns i Φ (-1) sm zero grp x (chart x hx)
    have zp : z₀ x∈S₀ := Bs ⟨z₀ x,interior_subset (visit hx),atZero⟩
    exact the_actual_corotating_positive_cylinder_determinant_is_the_zero_height_determinant_after_the_true_fixed_alpha_change
      i Φ (-1) sm zero grp x (chart x hx) (fun z=>(P₀ z).1) (fun z=>(P₀ z).2.1) (fun z=>(P₀ z).2.2)
      Gm γ₀ (actualEndFixedAlphaRadius x) γp rp drift y₀ rs ps Tr (plor _ zp).2.2.2 Gr
  have shape : ∀ᶠ n in l,∀z∈B₄,(Gα n z).transpose=Gα n z :=
    Filter.Eventually.of_forall fun n z _=>same_original_clock_free_written_ambient_is_symmetric (writeα n) (tα n) (U n ∘ f) z
  have uopen : IsOpen U₀ := (isOpen_Ioo.prod isOpen_interior).preimage originalCylinderAxisCL.continuous
  have zm : Continuous z₀ :=
    actualAxisRepack.symm.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨_,mov⟩ :=
    the_same_scaled_final_graph_uniformly_approaches_its_own_fixed_alpha_zero_time_phase_in_the_true_native_room
      l K₃ kc (Prod.snd : ℝ×Y→Y) univ isOpen_univ continuous_snd.continuousOn
      (fun _ _=>rfl) (fun _ _=>mem_univ _) u (vc.mono Ku)
  have phase (a : ℝ) (x : W) :
      originalChargedFixedAlphaPhaseLinear (a,originalCylinderAxisCL x)=actualAxisRepack.symm (a,x) := by
    change actualOriginalFixedAlphaPhaseEquiv (a,originalCylinderAxisCL x)=actualAxisRepack.symm (a,x)
    apply actualOriginalFixedAlphaPhaseEquiv.symm.injective
    rw [actualOriginalFixedAlphaPhaseEquiv.symm_apply_apply]
    rfl
  have e₁ : (fun n x=>originalChargedFixedAlphaPhaseLinear (u n x,originalCylinderAxisCL x))=im := by
    funext n x
    exact phase (u n x) x
  have e₀ : (fun x=>originalChargedFixedAlphaPhaseLinear (0,originalCylinderAxisCL x))=z₀ := by
    funext x
    exact phase 0 x
  have mv : TendstoUniformlyOn im z₀ l K₃ := by
    change TendstoUniformlyOn (fun n x=>originalChargedFixedAlphaPhaseLinear (u n x,originalCylinderAxisCL x))
      (fun x=>originalChargedFixedAlphaPhaseLinear (0,originalCylinderAxisCL x)) l K₃ at mov
    rwa [e₁,e₀] at mov
  obtain ⟨ent,hent,_,late⟩ := lebesgue_number_of_compact_open (kc.image zm) isOpen_interior (MapsTo.image_subset visit)
  have visits : ∀ᶠ n in l,MapsTo (im n) K₃ (interior B₄) := by
    filter_upwards [mv ent hent] with n close x hx
    exact late (z₀ x) ⟨x,hx,rfl⟩ (close x hx)
  let Cut := fun n=>U₀ ∩ (im n) ⁻¹' (interior B₄)
  apply the_same_true_fixed_alpha_physical_final_graphs_get_uniform_intrinsic_curvature_from_their_timelike_limit_and_original_two_height_jets
    l K₃ W₀ B₄ kc Wk D σ u s writeα tα Cut (fun _=>A') A₀ A₀c neg visit (fun x hx=>timeNeg x (Ku hx)) mv pos₀ (vc.mono Ku) (dc.mono Ku)
    B L Bn Ln sec sig conv shape (Filter.Eventually.of_forall bprice)
  · filter_upwards [physical] with n a x hx
    exact a.2.2.2.2.2 x (Ku hx)
  · filter_upwards [physical,visits,den] with n g xvisit un
    obtain ⟨us,ss,eq,onSec,pos,_⟩ := g
    have ims : ContDiffOn ℝ ∞ (im n) U₀ :=
      actualAxisRepack.symm.toContinuousLinearMap.contDiff.comp_contDiffOn (us.prodMk contDiffOn_id)
    have CutO : IsOpen (Cut n) := ims.continuousOn.isOpen_inter_preimage uopen isOpen_interior
    have wa : ContMDiffOn NativeSpaceTimeModel STModel ∞ (writeα n) A' :=
      ((ws n).mono inter_subset_right).comp
        (contMDiffOn_iff_contDiffOn.mpr (fa.mono inter_subset_left)) map
    refine ⟨CutO,Ao,fun x hx=>⟨Ku hx,xvisit hx⟩,BA,us.mono inter_subset_left,ss.mono inter_subset_left,wa,
      reg n,fun _ hx=>eq hx.1,fun x hx=>onSec x hx.1,Tα n,?_,fun x hx=>pos x hx.1⟩
    intro x hx
    have u := un (f (im n x)) (Bs ⟨im n x,interior_subset hx.2,rfl⟩)
    have same : s n x=write n (f (im n x)) := eq hx.1
    change U n (f (im n x))≠0 ∧ 1+H.g (s n x) (D.a⁻¹ • H.T (s n x)) (D.a⁻¹ • H.T (s n x))≠0
    rw [same]
    exact u

#print axioms the_same_actual_fixed_alpha_unit_slab_has_its_true_uniform_intrinsic_curvature_from_its_actual_negative_time_leg_and_the_two_original_height_jets
end
end EMClassification.Tod3.C30RSeatFlux
