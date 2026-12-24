import C30RSeatSpin.OriginalPhysicalTheSameMovingFixedAlphaFinalGraphSamplesItsOwnUniformOriginalSpacetimeFieldLimitsR2

/-! Read the positive degenerate-cylinder limit on a prescribed actual
final section. The clock-free Gram is that of its physical graph, not a
separately supplied positive metric with the same asymptotics. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 RestHarmonic StationaryRicci ChartCovariance C30RSeatEnds Recovery KNConverse StationaryTransform Matrix
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "W" => SpaceModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "R" => NativeOriginalEndGramParameters
local notation "D₀" => (Matrix Ix4 Ix4 ℝ × (E × ℂ))
local notation "V₃" => (Ix3→E)

private def sameOriginalEndJoinTrueColumns (p : D₀×V₃) : R :=
  (p.1.1,p.1.2.1,p.2,p.1.2.2)

private theorem same_original_end_join_true_columns_continuous :
    Continuous sameOriginalEndJoinTrueColumns := by
  have a : Continuous (fun p : D₀×V₃=>p.1.1) := continuous_fst.comp continuous_fst
  have t : Continuous (fun p : D₀×V₃=>p.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have u : Continuous (fun p : D₀×V₃=>p.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  exact a.prodMk (t.prodMk (continuous_snd.prodMk u))

private theorem same_original_end_true_primitive_pair_uniformly
    {I : Type*} (l : Filter I) (K : Set W) (Kc : IsCompact K)
    (F : I→W→D₀) (F₀ : W→D₀) (Fc : ContinuousOn F₀ K)
    (V : I→W→V₃) (V₀ : V₃)
    (f : TendstoUniformlyOn F F₀ l K) (v : TendstoUniformlyOn V (fun _=>V₀) l K) :
    ContinuousOn (fun x=>sameOriginalEndJoinTrueColumns (F₀ x,V₀)) K ∧
    TendstoUniformlyOn (fun n x=>sameOriginalEndJoinTrueColumns (F n x,V n x))
      (fun x=>sameOriginalEndJoinTrueColumns (F₀ x,V₀)) l K := by
  let c : W→D₀×V₃ := fun x=>(F₀ x,V₀)
  have cc : ContinuousOn c K := Fc.prodMk continuousOn_const
  have cU : TendstoUniformlyOn (fun n x=>(F n x,V n x)) c l K :=
    fun U hU=>tendsto_diag.eventually ((f.prodMk v) U hU)
  exact ⟨same_original_end_join_true_columns_continuous.comp_continuousOn cc,
    the_same_compact_limit_transports_uniformly_through_its_open_continuous_physical_read
      K Kc l (fun n x=>(F n x,V n x)) c cc cU univ isOpen_univ
      (fun _ _=>mem_univ _) sameOriginalEndJoinTrueColumns
      same_original_end_join_true_columns_continuous.continuousOn⟩

variable {M S C : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace W S] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
  [TopologicalSpace C] [ChartedSpace Y C] [IsManifold PC ∞ C]

local notation "Q" => OrbitSpace H.flow H.outside

set_option maxHeartbeats 1800000 in
theorem the_same_prescribed_final_section_on_its_true_fixed_alpha_graph_has_the_positive_cylinder_Gram_of_its_actual_original_corotating_model
    {I : Type*} (l : Filter I) (K : Set W) (Kc : IsCompact K)
    (D : RestActualOriginalPhysicalEndReceipt H τ) (σ : Q→H.actualOutsideOpen)
    (J : ℝ→ℝ×C→M) (Γ : C→ℝ) (Φ : C×ℝ→C)
    (i : C) (ε : I→ℝ) (s : I→W→M) (η : I→W→C) (v : I→W→ℝ)
    (t : I→E→E) (P₀ : E→D₀) (F U : Set E) (Uo : IsOpen U) (UF : U⊆F)
    (cont₀ : ContinuousOn P₀ U) :
    letI : ChartedSpace W Q := H.actualOrbitChartedSpace
    let χ := chartAt Y i
    let B := fun p : ℝ×Y=>χ (Φ (χ.symm p.2,p.1))
    let r := actualEndFixedAlphaRadius
    let a := actualEndFixedAlphaDirection
    let z := fun n (x : W)=>originalChargedFixedAlphaPhaseLinear (v n x,r x,B (-(r x*v n x),a x))
    let z₀ := fun x : W=>originalChargedFixedAlphaPhaseLinear (0,originalCylinderAxisCL x)
    let write := fun n=>originalChargedScaledCorotatingEvent J i Γ Φ (ε n)
    let ambient := fun n (p : E)=>(restMassActualNativeSpacetimeTensorPull (write n) H.g p,
      t n p,(1-knActualRawPhysicalMarkedErnst H D (write n p))/2)
    let V₀ := fun j : Ix3=>originalChargedFixedAlphaPhaseLinear (0,originalCylinderAxisCL (endUnitAxis j))
    let g := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let h := fun n=>restMassActualNativeSpatialSectionPull (s n) g
    let h₀ := fun x=>nativeOriginalEndSameScaledGram
      (sameOriginalEndJoinTrueColumns (P₀ (z₀ x),V₀))
    (∀q,H.actualOrbitProjection (σ q)=q) → ContMDiff CutModel STModel ∞ σ →
    ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ →
    (∀u: C,Φ (u,0)=u) → (∀u t w,Φ (u,t+w)=Φ (Φ (u,t),w)) →
    (∀x∈K,a x∈χ.target) → MapsTo z₀ K U →
    TendstoUniformlyOn v (fun _=>0) l K →
    TendstoUniformlyOn (fun n=>fderiv ℝ (v n)) (fun _=>0) l K →
    TendstoUniformlyOn ambient P₀ l F →
    (∀ᶠ n in l,∀x∈K,DifferentiableAt ℝ (v n) x ∧
      MDifferentiableAt NativeSpaceTimeModel STModel (write n) (z n x) ∧
      (mfderiv NativeSpaceTimeModel STModel (write n) (z n x)) (t n (z n x))=D.a⁻¹ • H.T (write n (z n x)) ∧
      (1:ℝ)/2≤1+H.g (s n x) (D.a⁻¹ • H.T (s n x)) (D.a⁻¹ • H.T (s n x)) ∧
      (1-knActualRawPhysicalMarkedErnst H D (s n x))/2≠0 ∧
      ∀ᶠ y in 𝓝 x,(∃q,s n y=(σ q).val) ∧
        s n y=write n (originalChargedNativePhaseVector (v n y,r y,χ (η n y))) ∧
        Φ (η n y,r y*v n y)=χ.symm (a y)) →
    (∀x∈K,∃(γ : Y→L[ℝ]Y→L[ℝ]ℝ) (γ₀ : ℝ) (drift y₀ : Y),
      0<γ₀ ∧ 0<r x ∧ (P₀ (z₀ x)).2.2≠0 ∧
      (∀u w: Y,γ u w=γ w u) ∧ (∀u : Y,u≠0→0<γ u u) ∧
      (P₀ (z₀ x)).2.1=originalChargedFixedAlphaPhaseLinear (0,0,y₀) ∧
      ∀j k : Ix4,(P₀ (z₀ x)).1 j k=actualNHDegenerateStaticTimeModel γ γ₀ (r x) drift
        (originalLinearPhaseReading (eAxis j)) (originalLinearPhaseReading (eAxis k))) →
    (∀ᶠ n in l,MapsTo (z n) K U) ∧
      ContinuousOn h₀ K ∧ (∀x∈K,0<(h₀ x).det) ∧ TendstoUniformlyOn h h₀ l K := by
  letI : ChartedSpace W Q := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  intro χ B r a z z₀ write ambient V₀ g h h₀ sec ss fs φ₀ act loc mem vc dc ac physical model
  obtain ⟨O,Oo,Ob,ou,oz⟩ :=
    the_real_corotating_motion_in_one_fixed_original_angular_chart_has_a_smooth_open_native_recut_and_its_zero_time_is_identity
      i Φ fs φ₀
  have ins : ∀x∈K,(0,a x)∈O := fun x hx=>(ou (a x)).mpr (loc x hx)
  have ds : ∀ᶠ n in l,∀x∈K,DifferentiableAt ℝ (v n) x :=
    physical.mono (fun _ hx x hK=>(hx x hK).1)
  obtain ⟨c₀,zc⟩ :=
    the_same_scaled_final_graph_uniformly_approaches_its_own_fixed_alpha_zero_time_phase_in_the_true_native_room
      l K Kc B O Oo Ob.continuousOn oz ins v vc
  obtain ⟨keep,arr⟩ :=
    the_same_old_uniform_ambient_field_limit_is_read_on_the_actual_moving_graph_when_the_late_physical_events_stay_in_its_buffer
      K Kc l z z₀ c₀ zc F U Uo UF mem ambient P₀ cont₀ ac
  let V := fun n x (j : Ix3)=>fderiv ℝ (z n) x (endUnitAxis j)
  have vC : TendstoUniformlyOn V (fun _=>V₀) l K :=
    the_same_fixed_alpha_scaled_height_and_native_first_jet_give_the_true_uniform_zero_time_spatial_column_limit_on_the_original_compact_annulus
      l K Kc B O Oo Ob oz ins v ds vc dc
  let p := fun n (x : W)=>sameOriginalEndJoinTrueColumns (ambient n (z n x),V n x)
  let p₀ := fun x=>sameOriginalEndJoinTrueColumns (P₀ (z₀ x),V₀)
  obtain ⟨p0c,pconv⟩ := same_original_end_true_primitive_pair_uniformly l K Kc
    (fun n x=>ambient n (z n x)) (fun x=>P₀ (z₀ x)) (cont₀.comp c₀ mem) V V₀ arr vC
  let mov : W×ℝ→ℝ×Y := fun q=>(-(r q.1*q.2),a q.1)
  have movC : Continuous mov :=
    (((r.continuous.comp continuous_fst).mul continuous_snd).neg).prodMk (a.continuous.comp continuous_fst)
  let X := mov ⁻¹' O
  have Xo : IsOpen X := Oo.preimage movC
  have cc : ContinuousOn (fun x : W=>(x,(0:ℝ))) K := (continuous_id.prodMk continuous_const).continuousOn
  have eq₀ : MapsTo (fun x : W=>(x,(0:ℝ))) K X := by
    intro x hx
    change (-(r x*0),a x)∈O
    simpa only [mul_zero,neg_zero] using ins x hx
  have iU : TendstoUniformlyOn (fun _ : I=>(id : W→W)) id l K :=
    fun _ h=>Filter.Eventually.of_forall (fun _ _ _=>refl_mem_uniformity h)
  have near : TendstoUniformlyOn (fun n x=>(x,v n x)) (fun x : W=>(x,(0:ℝ))) l K :=
    fun V hV=>tendsto_diag.eventually ((iU.prodMk vc) V hV)
  obtain ⟨G,Gu,_,Gx⟩ := lebesgue_number_of_compact_open (Kc.image_of_continuousOn cc) Xo (MapsTo.image_subset eq₀)
  have rotated : ∀ᶠ n in l,∀x∈K,(-(r x*v n x),a x)∈O := by
    filter_upwards [near G Gu] with n hn
    intro x hx
    exact Gx (x,0) ⟨x,hx,rfl⟩ (hn x hx)
  have read : ∀ᶠ n in l,EqOn (h n) (nativeOriginalEndSameScaledGram ∘ p n) K := by
    filter_upwards [physical,rotated] with n ex rot
    intro x hx
    obtain ⟨vd,wd,wt,q,U₁,ev⟩ := ex x hx
    have bd : DifferentiableAt ℝ B (-(r x*v n x),a x) :=
      (Ob.contDiffAt (Oo.mem_nhds (rot x hx))).differentiableAt (by simp)
    have col := the_fixed_final_graph_alpha_coordinates_give_the_actual_three_columns_of_its_same_dilated_original_Hodge_room
      J Γ Φ (ε n) i i (s n) (η n) (v n) x act φ₀
      (ev.mono (fun _ u=>u.2)) vd bd wd
    have place : write n (z n x)=s n x := col.1
    have tan : (mfderiv NativeSpaceTimeModel STModel (write n) (z n x)) (t n (z n x))=D.a⁻¹ • H.T (s n x) := by
      rw [←place]; exact wt
    have cv (j : Ix3) : (mfderiv NativeSpaceTimeModel STModel (write n) (z n x)) (V n x j)=
        (mfderiv NativeSpaceModel STModel (s n) x) (endUnitAxis j) := (col.2.2 j).1
    have old : (1-knActualRawPhysicalMarkedErnst H D (write n (z n x)))/2=
        (1-knActualRawPhysicalMarkedErnst H D (s n x))/2 := by rw [place]
    have real := the_same_actual_written_scaled_final_section_metric_is_its_original_native_clock_free_rank_Gram
      D σ (s n) x (write n) (z n x) (t n (z n x)) (V n x) sec ss col.2.1
      (ev.mono (fun _ u=>u.1)) place tan cv U₁ (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) q))
    change h n x=nativeOriginalEndSameScaledGram (p n x)
    unfold p sameOriginalEndJoinTrueColumns ambient
    rw [old]
    exact real
  have P (x : W) (hx : x∈K) :
      ∃ (L : W→L[ℝ]E) (d₀ : W),
        (p₀ x).2.1=L d₀ ∧ (∀j : Ix3,(p₀ x).2.2.1 j=L (endUnitAxis j)) ∧
        (p₀ x).2.2.2≠0 ∧
        (∀u w : W,sameEndCylinderUseOriginalMatrix (p₀ x) (L u) (L w)=sameEndCylinderUseOriginalMatrix (p₀ x) (L w) (L u)) ∧
        (∀u : W,u≠0→0<sameEndCylinderUseOriginalMatrix (p₀ x) (L u) (L u)) := by
    obtain ⟨γ,hγ,drift,yLim,gp,pr,ok,sy,po,clock,row⟩:=model x hx
    let G : Cov2 := fun _=>(P₀ (z₀ x)).1
    have core := (the_true_original_static_model_axis_receipt_pays_the_exact_same_model_bundle_for_the_fixed_alpha_cylinder_Gram
      G (z₀ x) γ hγ (r x) gp pr drift yLim (P₀ (z₀ x)).2.2 ok sy po row).1
    unfold p₀ sameOriginalEndJoinTrueColumns
    rw [clock]
    exact core
  exact ⟨keep,the_same_compact_scaled_primitive_limit_and_its_actual_positive_original_spatial_plane_produce_the_uniform_positive_horizontal_cylinder_Gram
    K Kc l p p₀ h p0c pconv read P⟩

#print axioms the_same_prescribed_final_section_on_its_true_fixed_alpha_graph_has_the_positive_cylinder_Gram_of_its_actual_original_corotating_model

end
end EMClassification.Tod3.C30RSeatFlux
