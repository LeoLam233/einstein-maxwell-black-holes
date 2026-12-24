import C30RSeatSpin.OriginalPhysicalTheSameActualZeroHeightHasItsOrdinaryMaximalGaugeInItsCanonicalRankRoomR4
import C30RSeatSpin.OriginalPhysicalTheSameCanonicalRankNormalIsTheActualM177ContactNormalOnTheUncutZeroGraphR5
import C30RSeatSpin.OriginalPhysicalTheSameFinalNativeProductAndM177AmbientRoomHaveLiteralSmoothInverseWritersR3
import C30RSeatSpin.OriginalMaximalGaugeUnderTrueAmbientRechartR2
import C30RSeatSpin.OriginalMaximalGaugeInEveryTrueMarkedEndChart
import integration_tod3.RestActualNativeJacobiForceCovariance

/-! The actual zero-height equation, in its *unshifted* stationary rank
room, supplies the apparent maximality premise of M177. The metric
in the original ambient chart is recovered by the inverse of that
same physical writer. The normal is the very observer already used
to prove the contact lapse inequality. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.RestHarmonic Tod3.ChartCovariance
  Tod3.StationaryTransform Tod3.StationaryRicci Tod3.Recovery
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false

private theorem c30rSamePhysicalRankRoomToActualAmbient
    (A G : Cov2) (F B : SpaceTimeModel → SpaceTimeModel)
    (U V : Set SpaceTimeModel) (uo : IsOpen U) (vo : IsOpen V)
    (FV : MapsTo F U V) (BU : MapsTo B V U) (right : RightInvOn B F V)
    (fs : ContDiffOn ℝ ∞ F U) (bs : ContDiffOn ℝ ∞ B V)
    (Ar : ∀ i k,ContDiffOn ℝ ∞ (fun y=>A y i k) U)
    (As : ∀ y,(A y).transpose=A y) (Gs : ∀ y,(G y).transpose=G y)
    (Ad : ∀ y∈U,(A y).det≠0) (pull : EqOn A (actualCoordinatePull F G) U)
    (z : SpaceTimeModel) (zu : z∈U) :
    WrittenIsometryAt A G F z ∧ ConnectionMap A G F z ∧
      MetricConnectionAt G (F z) := by
  have fd (x : SpaceTimeModel) (hx : x∈U) : DifferentiableAt ℝ F x :=
    ((fs x hx).contDiffAt (uo.mem_nhds hx)).differentiableAt (by simp)
  have bd (y : SpaceTimeModel) (hy : y∈V) : DifferentiableAt ℝ B y :=
    ((bs y hy).contDiffAt (vo.mem_nhds hy)).differentiableAt (by simp)
  have R (y : SpaceTimeModel) (hy : y∈V) : F (B y)=y := right hy
  have back : EqOn G (actualCoordinatePull B A) V := by
    intro y hy
    have germ : F ∘ B =ᶠ[𝓝 y] (id : SpaceTimeModel → SpaceTimeModel) :=
      (vo.eventually_mem hy).mono (fun t ht=>R t ht)
    have D : (fderiv ℝ F (B y)).comp (fderiv ℝ B y)=
        ContinuousLinearMap.id ℝ SpaceTimeModel :=
      ((fd (B y) (BU hy)).hasFDerivAt.comp y (bd y hy).hasFDerivAt).fderiv.symm.trans
        (germ.fderiv_eq.trans (hasFDerivAt_id y).fderiv)
    have I (v : SpaceTimeModel) : fderiv ℝ F (B y) (fderiv ℝ B y v)=v :=
      DFunLike.congr_fun D v
    ext i k
    rw [actual_coordinatePull_chartB B _ _ (bd y hy)]
    let a := fderiv ℝ B y (eAxis i)
    let b := fderiv ℝ B y (eAxis k)
    change G y i k=chartB A (B y) a b
    calc
      _ = chartB G y (eAxis i) (eAxis k) := (by rw [chartB_axes])
      _ = chartB G (F (B y)) (fderiv ℝ F (B y) a) (fderiv ℝ F (B y) b) := by
        rw [show fderiv ℝ F (B y) a=eAxis i from I _,show fderiv ℝ F (B y) b=eAxis k from I _,R y hy]
      _ = chartB (actualCoordinatePull F G) (B y) a b :=
        (rest_mass_actual_coordinate_pull_reads_arbitrary_tangent_slots F G (B y) (fd (B y) (BU hy)) a b).symm
      _ = chartB A (B y) a b := by simp only [chartB_eval,pull (BU hy)]
  have Gr (i k : Ix4) : ContDiffOn ℝ ∞ (fun y=>G y i k) V :=
    (actual_coordinatePull_smoothOn A B V U vo bs BU Ar i k).congr
      (fun y hy=>congrArg (fun C : Matrix Ix4 Ix4 ℝ=>C i k) (back hy))
  have Gd (y : SpaceTimeModel) (hy : y∈V) : (G y).det≠0 := by
    intro H
    apply Ad (B y) (BU hy)
    have eq := congrArg Matrix.det (pull (BU hy))
    simpa [actualCoordinatePull,Matrix.det_mul,R y hy,H] using eq
  obtain ⟨conn,_,_⟩ := rest_mass_actual_regular_metric_pull_has_true_connection_map
    A G F U V uo vo fs FV Ar Gr As Gs Ad Gd pull z zu
  have iso : WrittenIsometryAt A G F z := by
    refine ⟨((fs z zu).contDiffAt (uo.mem_nhds zu)).of_le (by simp),?_⟩
    filter_upwards [uo.eventually_mem zu] with y hy
    intro a b
    change chartB G (F y) (fderiv ℝ F y a) (fderiv ℝ F y b)=chartB A y a b
    rw [←rest_mass_actual_coordinate_pull_reads_arbitrary_tangent_slots F G y (fd y hy) a b]
    simp only [chartB_eval,pull hy]
  exact ⟨iso,conn,actual_genericChartMetricConnectionAt G V vo Gr
    (fun y i k=>(congrArg (fun C : Matrix Ix4 Ix4 ℝ=>C k i) (Gs y))) Gd (F z) (FV zu)⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S] {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

theorem c30rTod5_the_actual_zero_parameter_graph_and_its_own_contact_normal_already_pay_the_exact_M177_maximality_premise_in_every_genuine_orbit_room
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (unit : D.a=1) (ea : D.electric=Q.a) (eb : D.magnetic=Q.b) (eps : D.twist=Q.ψ)
    (u : C30RBase H→ℝ) (subcritical : ∀ x∈H.outside,c30rOriginalF H x<1) :
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    let σ : C30RBase H→H.actualOutsideOpen := fun q=>D.product (u q,q)
    let κ : C30RBase H→M := fun q=>(σ q).val
    let met := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let ν := c30rTod5SamePhysicalCanonicalFinalNormal D Q u
    ContMDiff CutModel RModel ∞ u →
    (∀q,c30rZeroPhysicalGraphLaw D Q q (c30rNativeHeight H u q)) →
    ∀ (q : C30RBase H) (e : OpenPartialHomeomorph (C30RBase H) SpaceModel),
      q∈e.source → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
      ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
      let p := κ q
      let ch := extChartAt STModel p
      let g := coordTensor met p
      MetricConnectionAt g (ch p) ∧
        actualGraphImmersionMaximalGauge g (ch ∘ (κ ∘ e.symm))
          (fun y=>chartForward p (κ (e.symm y)) (ν (e.symm y))) (e q)=0 := by
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  intro σ κ met ν uc law q e eq es ei p ch g
  let o := extChartAt CutModel q
  let b := c30rModelCenter H q
  let w := c30rNativeHeight H u q
  let j := c30rHeightPoint w
  let z := j b
  let r := c30rSourceRoom D q
  let F := ch ∘ r
  let B := (actualRecoveryExtendDOC H 0 (actualAffineProductWrite D.product.symm q 0)) ∘ ch.symm
  let v := c30rCanonicalHeightGauge D Q q 0 w
  let A := c30rSourceRankField D Q q 0 v
  let n := c30rTrueRankedNormal D Q q 0 v (c30rHeightSlope w)
  have qo : q∈o.source := mem_extChartAt_source q
  have bt : b∈o.target := o.map_source qo
  have old : o.symm b=q := o.left_inv qo
  have zi : c30rInsideSource H q z := by
    change (actualAxisRepack (j b)).2∈o.target
    rw [c30rHeightPoint_spatial]
    exact bt
  have event : r z=p := c30rSourceRoom_reads_graph_event D q u
  obtain ⟨_,_,_,ma,O,Oo,zO,Ar,Ad,As⟩ :=
    c30rTod5_the_true_zero_height_graph_already_has_its_own_ordinary_maximal_gauge_in_its_canonical_rank_room
      D Q u q subcritical uc (law q)
  obtain ⟨U₀,V₀,Uo₀,Vo₀,zU₀,FV₀,BU₀,left,right,fs₀,bs₀,src,_⟩ :=
    c30rTod5_one_actual_original_product_room_and_its_same_M177_ambient_chart_have_literal_inverse_writers_on_true_open_sets D q z zi
  have event₀ : c30rSourceRoom D q z=p := event
  rw [event₀] at FV₀ BU₀ left right fs₀ bs₀ src
  let U := U₀ ∩ O
  let V := V₀ ∩ B ⁻¹' O
  have uo : IsOpen U := Uo₀.inter Oo
  have vo : IsOpen V := bs₀.continuousOn.isOpen_inter_preimage Vo₀ Oo
  have zu : z∈U := ⟨zU₀,zO⟩
  have FV : MapsTo F U V := by
    intro x hx
    refine ⟨FV₀ hx.1,?_⟩
    change B (F x)∈O
    have inv : B (F x)=x := left hx.1
    rw [inv]
    exact hx.2
  have BU : MapsTo B V U := fun _ hy=>⟨BU₀ hy.1,hy.2⟩
  have fs : ContDiffOn ℝ ∞ F U := fs₀.mono inter_subset_left
  have bs : ContDiffOn ℝ ∞ B V := bs₀.mono inter_subset_left
  have mdSym (x : M) (i k : TVec x) : met x i k=met x k i := by
    change _ * (H.g x _ _) = _ * (H.g x _ _)
    exact congrArg (fun t : ℝ=>_ * t) (actualMetric_symmetry H.g H.lorentz x _ _)
  have gSym (x : SpaceTimeModel) : (g x).transpose=g x := by
    ext i k
    change met (ch.symm x) _ _ = met (ch.symm x) _ _
    exact mdSym _ _ _
  have pull : EqOn A (actualCoordinatePull F g) U := by
    intro x hx
    have here := src x hx.1
    have read := rest_mass_actual_native_spacetime_tensor_reads_any_written_ambient
      r met x p (c30rSourceRoomSmooth D q x here.1) here.2
    rw [←read]
    ext i k
    exact (c30rTod5_the_true_M177_metric_in_the_original_unnormalized_height_room_is_the_canonical_rank_metric_of_the_same_actual_zero_graph
      D Q unit ea eb eps u q x here.1 (subcritical _
        (D.product ((actualAxisRepack x).1,o.symm (actualAxisRepack x).2)).property) uc i k).symm
  obtain ⟨iso,conn,G⟩ := c30rSamePhysicalRankRoomToActualAmbient A g F B U V uo vo FV BU
    (fun _ hy=>right hy.1) fs bs (fun i k=>(Ar i k).mono inter_subset_right)
    As gSym (fun y hy=>Ad y hy.2) pull z zu
  have Gp : MetricConnectionAt g (ch p) := by
    change MetricConnectionAt g (ch (r z)) at G
    rwa [event] at G
  have jj (y : SpaceModel) (hy : y∈o.target) : ContDiffAt ℝ ∞ j y := by
    have iw : ContMDiffAt CutModel CutModel ∞ o.symm y :=
      (contMDiffOn_extChartAt_symm (I:=CutModel) (n:=∞) q).contMDiffAt
        ((isOpen_extChartAt_target q).mem_nhds hy)
    have ww : ContDiffAt ℝ ∞ w y := contMDiffAt_iff_contDiffAt.mp (uc.contMDiffAt.comp y iw)
    exact actualAxisRepack.symm.contDiff.contDiffAt.comp y (ww.prodMk contDiffAt_id)
  have near : ∀ᶠ y in 𝓝 b,DifferentiableAt ℝ j y ∧ DifferentiableAt ℝ F (j y) := by
    filter_upwards [(isOpen_extChartAt_target q).eventually_mem bt,
      (jj b bt).continuousAt.eventually (uo.eventually_mem zu)] with y hy hu
    exact ⟨(jj y hy).differentiableAt (by simp),
      ((fs (j y) hu).contDiffAt (uo.mem_nhds hu)).differentiableAt (by simp)⟩
  let normal : C30RBase H → SpaceTimeModel := fun y=>chartForward p (κ y) (ν y)
  let pushed : SpaceModel → SpaceTimeModel := fun y=>fderiv ℝ F (j y) (n (j y))
  have immersion : F ∘ j = ch ∘ (κ ∘ o.symm) := by
    funext y
    change ch (c30rSourceRoom D q (actualAxisRepack.symm (u (o.symm y),y))) =
      ch (D.product (u (o.symm y),o.symm y)).val
    simp only [c30rSourceRoom,ContinuousLinearEquiv.apply_symm_apply,o]
  have normalEq : pushed b=(normal ∘ o.symm) b := by
    let J : SpaceTimeModel →L[ℝ] SpaceTimeModel := mfderiv STModel STModel r z
    have cs : ContMDiffAt STModel STModel ∞ ch p :=
      contMDiffAt_extChartAt' (mem_chart_source SpaceTimeModel p)
    have chd : MDifferentiableAt STModel STModel ch (r z) := by
      rw [event]
      exact cs.mdifferentiableAt (by simp)
    have c : (mfderiv STModel STModel F z : SpaceTimeModel →L[ℝ] SpaceTimeModel)=
        (mfderiv STModel STModel ch (r z) : SpaceTimeModel →L[ℝ] SpaceTimeModel).comp J :=
      mfderiv_comp z chd ((c30rSourceRoomSmooth D q z zi).mdifferentiableAt (by simp))
    have ff : (mfderiv STModel STModel F z : SpaceTimeModel →L[ℝ] SpaceTimeModel)=fderiv ℝ F z :=
      mfderiv_eq_fderiv
    let dch (x : M) : SpaceTimeModel →L[ℝ] SpaceTimeModel := mfderiv STModel STModel ch x
    have middle : dch (r z)=dch p := congrArg dch event
    have p₁ : pushed b=dch (r z) (J (n z)) :=
      congrArg (fun L : SpaceTimeModel →L[ℝ] SpaceTimeModel=>L (n z)) (ff.symm.trans c)
    have p₂ : dch (r z) (J (n z))=dch p (J (n z)) :=
      congrArg (fun L : SpaceTimeModel →L[ℝ] SpaceTimeModel=>L (J (n z))) middle
    have p₃ : dch p (J (n z))=normal q := rfl
    have p₄ : normal q=(normal ∘ o.symm) b := (congrArg normal old).symm
    exact p₁.trans (p₂.trans (p₃.trans p₄))
  have native := (kn_actual_the_actual_ambient_isometry_and_its_original_connection_transport_keep_the_same_induced_maximal_gauge_with_its_pushed_true_normal
    A g j (n∘j) F b ((jj b bt).of_le (by norm_num)) near iso conn).trans ma
  change actualGraphImmersionMaximalGauge g (F∘j) pushed b=0 at native
  rw [immersion] at native
  have k : actualGraphImmersionNativeK g (ch ∘ (κ ∘ o.symm)) pushed b =
      actualGraphImmersionNativeK g (ch ∘ (κ ∘ o.symm)) (normal ∘ o.symm) b := by
    ext i k
    unfold actualGraphImmersionNativeK actualGraphImmersionNativeKField
    rw [normalEq]
  have base : actualGraphImmersionMaximalGauge g (ch ∘ (κ ∘ o.symm)) (normal ∘ o.symm) b=0 := by
    unfold actualGraphImmersionMaximalGauge at native ⊢
    rwa [k] at native
  obtain ⟨ss,_,_,ort,pos,_⟩ :=
    c30rTod5_the_same_original_rank_normal_is_the_actual_positive_contact_normal_and_pays_the_M177_spacelike_Gram
      D Q unit ea eb eps u subcritical uc law
  have κs : ContMDiff CutModel STModel ∞ κ :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp ss
  let o₀ := chartAt SpaceModel q
  have qo₀ : q∈o₀.source := mem_chart_source SpaceModel q
  have os : ContMDiffOn CutModel NativeSpaceModel ∞ o₀ o₀.source :=
    contMDiffOn_chart (I := CutModel) (n := ∞) (x := q)
  have oi : ContMDiffOn NativeSpaceModel CutModel ∞ o₀.symm o₀.target :=
    contMDiffOn_chart_symm (I := CutModel) (n := ∞) (x := q)
  refine ⟨Gp,?_⟩
  exact (kn_actual_the_original_spacelike_section_and_its_own_normal_keep_their_true_maximal_gauge_in_two_arbitrary_genuine_smooth_orbit_charts_at_the_same_original_event
    met mdSym κ κs ν ort pos o₀ e q qo₀ eq os es oi ei Gp).trans base

#print axioms c30rTod5_the_actual_zero_parameter_graph_and_its_own_contact_normal_already_pay_the_exact_M177_maximality_premise_in_every_genuine_orbit_room
end
end EMClassification.Tod4

