import C30RSeatSpin.OriginalPhysicalTheSameActualFixedAlphaGraphPaysItsIntrinsicScalarFromItsClockFreeWrittenMetricAndThirdHeightJetsR2
import C30RSeatSpin.OriginalPhysicalTheActualTimelikeCorotatingEndHasItsSameInducedScalarFromOnlyTheTwoFixedAlphaHeightJetsR2

/-! Ambient derivatives are measured before composing with the actual
fixed-alpha graph. Combined with the negative physical time leg, the
two actual height jets control the exact induced scalar, with no
third-derivative price for the height. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Filter Function Set Matrix Tod4 RestHarmonic SpinClifford Recovery StationaryRicci ChartCovariance
  StationaryTransform
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

local notation "X" => SpaceTimeModel
local notation "Y" => SpaceModel


private theorem native_end_space_axis_in_the_literal_time_space_repack (i : Ix3) :
    actualAxisRepack (eAxis i.succ)=(0,endUnitAxis i) := by
  apply Prod.ext
  · change (eAxis i.succ) 0=0
    simp [eAxis,Fin.succ_ne_zero,Ne.symm]
  · ext j
    change (eAxis i.succ) j.succ=(endUnitAxis i) j
    simp [eAxis,endUnitAxis,eq_comm]

private theorem native_end_sheared_block_is_the_same_three_literal_graph_columns
    (g : Cov2) (T : X→X) (U : X→ℂ) (u : Y→ℝ) (x : Y) (du : DifferentiableAt ℝ u x) :
    let z := actualGraphTiltedRepackImmersion u x
    let V := fun i : Ix3=>fderiv ℝ (actualGraphTiltedRepackImmersion u) x (endUnitAxis i)
    c30rTod5NativeScaledInducedMetric (actualOriginalEndClockFreeWrittenAmbient g T U) u x=
      nativeOriginalEndSameScaledGram (g z,T z,V,U z) := by
  intro z V
  have column (i : Ix3) : V i=(normCutSpatialPartial u x i) • eAxis 0+eAxis i.succ := by
    change fderiv ℝ (actualGraphTiltedRepackImmersion u) x (endUnitAxis i)=_
    rw [actualGraph_same_tilted_repack_immersion_true_differential u x (endUnitAxis i) du]
    apply actualAxisRepack.injective
    rw [ContinuousLinearEquiv.apply_symm_apply,map_add,map_smul,actual_axisRepack_axis0,
      native_end_space_axis_in_the_literal_time_space_repack]
    simp [normCutSpatialPartial]
  ext i j
  change actualFillingAdaptedSpatialMetric
    (actualFillingGraphShearedMetric (actualOriginalEndClockFreeWrittenAmbient g T U z)
      (fun k=>normCutSpatialPartial u x k)) i j=_
  rw [c30rTod5_the_actual_sheared_graph_metric_has_the_same_original_four_physical_pullback_terms]
  let R := nativeOriginalEndCylinderRankForm (chartB g z) (T z) (Complex.normSq (U z))
  let p := fun k=>normCutSpatialPartial u x k
  change R (eAxis i.succ) (eAxis j.succ)+R (eAxis i.succ) (eAxis 0)*p j+
    R (eAxis 0) (eAxis j.succ)*p i+R (eAxis 0) (eAxis 0)*p i*p j=R (V i) (V j)
  rw [column i,column j]
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

private theorem physical_restriction_jet
    (f : SpaceTimeModel → ℝ) (u : SpaceModel → ℝ)
    (O : Set SpaceModel) (U : Set SpaceTimeModel) (Oo : IsOpen O) (Uo : IsOpen U)
    (uS : ContDiffOn ℝ ∞ u O) (fS : ContDiffOn ℝ ∞ f U)
    (map : MapsTo (actualGraphTiltedRepackImmersion u) O U)
    (x : SpaceModel) (hx0 : x∈O) (d e : Ix3) :
    let φ := actualGraphTiltedRepackImmersion u
    let L := actualAxisRepack.symm.toContinuousLinearMap
    let p := fun i y=>normCutSpatialPartial u y i
    let v := fun i=>L (p i x,endUnitAxis i)
    normCutSpatialPartial (f ∘ φ) x d=fderiv ℝ f (φ x) (v d) ∧
    fderiv ℝ (fun y=>normCutSpatialPartial (f ∘ φ) y d) x (endUnitAxis e)=
      ((fderiv ℝ (fderiv ℝ f) (φ x)) (v e)) (v d)+
        fderiv ℝ f (φ x) (L (normCutSpatialPartial (p d) x e,0)) := by
  intro φ L p v
  let V : SpaceModel → SpaceTimeModel := fun y=>L (p d y,endUnitAxis d)
  have φs : ContDiffOn ℝ ∞ φ O :=
    (L.contDiff.comp_contDiffOn (uS.prodMk contDiffOn_id))
  have Dφ {y : SpaceModel} (hxY : y∈O) : DifferentiableAt ℝ φ y :=
    (φs.contDiffAt (Oo.mem_nhds hxY)).differentiableAt (by simp)
  have Du {y : SpaceModel} (hxY : y∈O) : DifferentiableAt ℝ u y :=
    (uS.contDiffAt (Oo.mem_nhds hxY)).differentiableAt (by simp)
  have f1 {y : SpaceModel} (hxY : y∈O) : DifferentiableAt ℝ f (φ y) :=
    (fS.contDiffAt (Uo.mem_nhds (map hxY))).differentiableAt (by simp)
  have j1 {y : SpaceModel} (hxY : y∈O) (i : Ix3) :
      normCutSpatialPartial (f∘φ) y i=fderiv ℝ f (φ y) (L (p i y,endUnitAxis i)) := by
    change fderiv ℝ (f∘φ) y (endUnitAxis i)=_
    rw [((f1 hxY).hasFDerivAt.comp y (Dφ hxY).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply]
    rw [actualGraph_same_tilted_repack_immersion_true_differential u y (endUnitAxis i) (Du hxY)]
    rfl
  refine ⟨j1 hx0 d,?_⟩
  have germ : (fun y=>normCutSpatialPartial (f ∘ φ) y d) =ᶠ[𝓝 x]
      fun y=>fderiv ℝ f (φ y) (V y) := by
    filter_upwards [Oo.mem_nhds hx0] with y hxY
    exact j1 hxY d
  rw [germ.fderiv_eq]
  have f1s : ContDiffOn ℝ ∞ (fderiv ℝ f) U := fS.fderiv_of_isOpen Uo (by simp)
  have f2 : DifferentiableAt ℝ (fderiv ℝ f) (φ x) :=
    (f1s.contDiffAt (Uo.mem_nhds (map hx0))).differentiableAt (by simp)
  have A : HasFDerivAt (fun y=>fderiv ℝ f (φ y))
      ((fderiv ℝ (fderiv ℝ f) (φ x)).comp (fderiv ℝ φ x)) x :=
    f2.hasFDerivAt.comp x (Dφ hx0).hasFDerivAt
  have ps : ContDiffOn ℝ ∞ (p d) O :=
    (uS.fderiv_of_isOpen Oo (by simp)).clm_apply contDiffOn_const
  have pd : DifferentiableAt ℝ (p d) x :=
    (ps.contDiffAt (Oo.mem_nhds hx0)).differentiableAt (by simp)
  let Ld : SpaceModel →L[ℝ] (ℝ × SpaceModel) :=
    (fderiv ℝ (p d) x).prod (0 : SpaceModel →L[ℝ] SpaceModel)
  have B : HasFDerivAt V (L.comp Ld) x := by
    exact L.hasFDerivAt.comp x
      (pd.hasFDerivAt.prodMk (hasFDerivAt_const (c:=endUnitAxis d) x))
  rw [(A.clm_apply B).fderiv]
  have v0 : fderiv ℝ φ x (endUnitAxis e)=v e :=
    actualGraph_same_tilted_repack_immersion_true_differential u x (endUnitAxis e) (Du hx0)
  change fderiv ℝ f (φ x) (L (normCutSpatialPartial (p d) x e,0)) +
      ((fderiv ℝ (fderiv ℝ f) (φ x)) (fderiv ℝ φ x (endUnitAxis e))) (v d)=_
  rw [v0,add_comm]

def originalFixedAlphaClockFreeRestrictionJetScale (C L S : ℝ) : ℝ :=
  let J := actualAxisRepack.symm.toContinuousLinearMap
  let A := L+∑ d:Ix3,‖endUnitAxis d‖
  let B := ‖J‖*A
  let E := ‖J‖*L
  C+C*B+(C*B*B+C*E)+L+S

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace X M] [ChartedSpace Y S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

theorem the_true_original_clock_free_graph_pays_its_own_physical_induced_curvature_on_the_fixed_alpha_room_from_the_two_actual_height_jets
    (D : RestActualOriginalPhysicalEndReceipt H τ)
    (σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (s : Y→M) (write : X→M) (t : X→X) (u : Y→ℝ) (O : Set Y) (V : Set X)
    (Oo : IsOpen O) (Vo : IsOpen V) :
    letI : ChartedSpace Y (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let im := actualGraphTiltedRepackImmersion u
    let U := fun z=>(1-knActualRawPhysicalMarkedErnst H D (write z))/2
    let G := actualOriginalEndClockFreeWrittenAmbient (restMassActualNativeSpacetimeTensorPull write H.g) t U
    let h := restMassActualNativeSpatialSectionPull s (knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ)
    (∀q,H.actualOrbitProjection (σ q)=q) → ContMDiff CutModel STModel ∞ σ →
    ContDiffOn ℝ ∞ u O → ContMDiffOn NativeSpaceModel STModel ∞ s O →
    ContMDiffOn NativeSpaceTimeModel STModel ∞ write V →
    MapsTo im O V → EqOn s (write ∘ im) O →
    (∀x∈O,∃q,s x=(σ q).val) →
    (∀z∈V,mfderiv NativeSpaceTimeModel STModel write z (t z)=D.a⁻¹ • H.T (write z)) →
    (∀x∈O,U (im x)≠0 ∧ 1+H.g (s x) (D.a⁻¹ • H.T (s x)) (D.a⁻¹ • H.T (s x))≠0) →
    (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) V) →

    ∀ (C L S₀ δ : ℝ),0≤C→0≤L→0≤S₀→0<δ→
    (∀z∈V,∀ i j,let g:=fun w=>G w i j;
      |g z|≤C ∧ ‖fderiv ℝ g z‖≤C ∧ ‖fderiv ℝ (fderiv ℝ g) z‖≤C) →
    (∀x∈O,∀i,let d:=fun y=>normCutSpatialPartial u y i;
      |d x|≤L ∧ ∀j,|normCutSpatialPartial d x j|≤L) →
    (∀x∈O,let g:=G (im x); g.transpose=g ∧ δ≤ -(g 0 0)) →
    (∀x∈O,∀i j,|((c30rTod5NativeScaledInducedMetric G u x)⁻¹) i j|≤S₀) →
    (∀x∈O,∀v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v) →
    EqOn h (c30rTod5NativeScaledInducedMetric G u) O ∧
      ∀x∈O,|actualNativeFullScalarCurvature h x|≤
        actualPhysicalOpticalCurvatureTwoJetPrice
          (actualFixedAlphaOpticalCurvatureTwoJetScale δ (originalFixedAlphaClockFreeRestrictionJetScale C L S₀)) := by
  letI : ChartedSpace Y (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro im U G h sec σs us ss ws map events onSection tv denominators Gs C L S₀ δ Cp Lp Sn dp Gjets pJ line inv pos
  have ud (x : Y) (hx : x∈O) : DifferentiableAt ℝ u x :=
    ((us.contDiffAt (Oo.mem_nhds hx))).differentiableAt (by simp)
  have pS : ContDiffOn ℝ ∞ im O :=
    actualAxisRepack.symm.toContinuousLinearMap.contDiff.comp_contDiffOn (us.prodMk contDiffOn_id)
  have exactMetric : EqOn h (c30rTod5NativeScaledInducedMetric G u) O := by
    intro x hx
    have g : s=ᶠ[𝓝 x]write ∘ im := (Oo.eventually_mem hx).mono events
    have secg : ∀ᶠ y in 𝓝 x,∃q,s y=(σ q).val := (Oo.eventually_mem hx).mono onSection
    let z := im x
    let L₀ := fderiv ℝ im x
    let V₀ := fun i : Ix3=>L₀ (endUnitAxis i)
    have ms := (ss.contMDiffAt (Oo.mem_nhds hx)).mdifferentiableAt (by simp)
    have mw := (ws.contMDiffAt (Vo.mem_nhds (map hx))).mdifferentiableAt (by simp)
    have mid : DifferentiableAt ℝ im x := ((pS.contDiffAt (Oo.mem_nhds hx))).differentiableAt (by simp)
    have same : write z=s x := (events hx).symm
    have tangent (i : Ix3) : mfderiv NativeSpaceTimeModel STModel write z (V₀ i)=
        mfderiv NativeSpaceModel STModel s x (endUnitAxis i) := by
      rw [g.mfderiv_eq (I:=NativeSpaceModel) (I':=STModel),
        mfderiv_comp x mw mid.mdifferentiableAt,mfderiv_eq_fderiv]
      rfl
    have tm : mfderiv NativeSpaceTimeModel STModel write z (t z)=D.a⁻¹ • H.T (s x) := by
      rw [←same]
      exact tv z (map hx)
    have nz : (1-knActualRawPhysicalMarkedErnst H D (s x))/2≠0 :=
      same ▸ (denominators x hx).1
    have geometric := the_same_actual_written_scaled_final_section_metric_is_its_original_native_clock_free_rank_Gram
      D σ s x write z (t z) V₀ sec σs ms secg same tm tangent nz (denominators x hx).2
    have graph := native_end_sheared_block_is_the_same_three_literal_graph_columns
      (restMassActualNativeSpacetimeTensorPull write H.g) t U u x (ud x hx)
    change h x=nativeOriginalEndSameScaledGram
      (restMassActualNativeSpacetimeTensorPull write H.g z,t z,V₀,(1-knActualRawPhysicalMarkedErnst H D (s x))/2) at geometric
    have Ueq : U z=(1-knActualRawPhysicalMarkedErnst H D (s x))/2 := by
      change (1-knActualRawPhysicalMarkedErnst H D (write z))/2=_
      rw [same]
    rw [←Ueq] at geometric
    exact geometric.trans graph.symm
  have sp : ∀x∈O,∀v : Tangent,v≠0→0<spinPhysicalQuadratic (c30rTod5NativeScaledInducedMetric G u x) v := by
    intro x hx v hv
    rw [←exactMetric hx]
    exact pos x hx v hv
  let φ := actualGraphTiltedRepackImmersion u
  let J := actualAxisRepack.symm.toContinuousLinearMap
  let A := L+∑ d : Ix3,‖endUnitAxis d‖
  let B := ‖J‖*A
  let E := ‖J‖*L
  have A0 : 0≤A := add_nonneg Lp (Finset.sum_nonneg (fun _ _=>norm_nonneg _))
  have B0 : 0≤B := mul_nonneg (norm_nonneg _) A0
  have E0 : 0≤E := mul_nonneg (norm_nonneg _) Lp
  let M := C + C*B + (C*B*B+C*E)
  have M0 : 0≤M := by dsimp only [M]; positivity
  have φs : ContDiffOn ℝ ∞ φ O :=
    J.contDiff.comp_contDiffOn (us.prodMk contDiffOn_id)
  have gS (i j : Ix4) : ContDiffOn ℝ ∞ (fun x=>G (φ x) i j) O :=
    (Gs i j).comp φs map
  have gJ (x : SpaceModel) (hx0 : x∈O) (i j : Ix4) :
      let f := fun y=>G (φ y) i j
      |f x|≤M ∧ (∀ d,|normCutSpatialPartial f x d|≤M) ∧
       ∀ d e,|fderiv ℝ (fun y=>normCutSpatialPartial f y d) x (endUnitAxis e)|≤M := by
    intro g
    let f := fun z=>G z i j
    obtain ⟨val,df,ddf⟩ := Gjets (φ x) (map hx0) i j
    let col (d : Ix3) := J (normCutSpatialPartial u x d,endUnitAxis d)
    have vb (d : Ix3) : ‖col d‖≤B := by
      refine (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      change ‖(normCutSpatialPartial u x d,endUnitAxis d)‖≤A
      rw [Prod.norm_def]
      apply max_le
      · rw [Real.norm_eq_abs]
        exact (pJ x hx0 d).1.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>norm_nonneg _))
      · have e₀ : ‖endUnitAxis d‖≤∑ k : Ix3,‖endUnitAxis k‖ :=
          Finset.single_le_sum (f:=fun k : Ix3=>‖endUnitAxis k‖)
            (fun k _=>norm_nonneg _) (Finset.mem_univ d)
        exact e₀.trans (le_add_of_nonneg_left Lp)
    have we (d e : Ix3) :
        ‖J (normCutSpatialPartial (fun y=>normCutSpatialPartial u y d) x e,0)‖≤E := by
      refine (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [Prod.norm_def,Real.norm_eq_abs,norm_zero,max_eq_left (abs_nonneg _)]
      exact (pJ x hx0 d).2 e
    refine ⟨val.trans ?_,?_,?_⟩
    · have hB := mul_nonneg Cp B0
      have hBB := mul_nonneg hB B0
      have hE := mul_nonneg Cp E0
      dsimp only [M]
      linarith only [hB,hBB,hE]
    · intro d
      have r := (physical_restriction_jet f u O V Oo Vo us (Gs i j) map x hx0 d d).1
      change |normCutSpatialPartial (f ∘ φ) x d|≤M
      rw [r,←Real.norm_eq_abs]
      have b := (fderiv ℝ f (φ x)).le_opNorm (col d)
      have s : ‖fderiv ℝ f (φ x)‖*‖col d‖≤C*B :=
        mul_le_mul df (vb d) (norm_nonneg _) Cp
      have hBB := mul_nonneg (mul_nonneg Cp B0) B0
      have hE := mul_nonneg Cp E0
      exact (b.trans s).trans (by dsimp only [M]; linarith only [Cp,hBB,hE])
    · intro d e
      let W := J (normCutSpatialPartial (fun y=>normCutSpatialPartial u y d) x e,0)
      have r := (physical_restriction_jet f u O V Oo Vo us (Gs i j) map x hx0 d e).2
      change |fderiv ℝ (fun y=>normCutSpatialPartial (f ∘ φ) y d) x (endUnitAxis e)|≤M
      rw [r,←Real.norm_eq_abs]
      change ‖((fderiv ℝ (fderiv ℝ f) (φ x)) (col e)) (col d)+fderiv ℝ f (φ x) W‖≤M
      have T₁ : ‖(fderiv ℝ (fderiv ℝ f) (φ x)) (col e)‖≤C*B :=
        ((fderiv ℝ (fderiv ℝ f) (φ x)).le_opNorm (col e)).trans
          (mul_le_mul ddf (vb e) (norm_nonneg _) Cp)
      have T₂ : ‖((fderiv ℝ (fderiv ℝ f) (φ x)) (col e)) (col d)‖≤C*B*B :=
        (((fderiv ℝ (fderiv ℝ f) (φ x)) (col e)).le_opNorm (col d)).trans
          (mul_le_mul T₁ (vb d) (norm_nonneg _) (mul_nonneg Cp B0))
      have F : ‖fderiv ℝ f (φ x) W‖≤C*E :=
        ((fderiv ℝ f (φ x)).le_opNorm W).trans
          (mul_le_mul df (we d e) (norm_nonneg _) Cp)
      exact ((norm_add_le _ _).trans (add_le_add T₂ F)).trans
        (by dsimp only [M]; linarith only [Cp,mul_nonneg Cp B0])

  let K := originalFixedAlphaClockFreeRestrictionJetScale C L S₀
  have eq : K=M+L+S₀ := rfl
  have K0 : 0≤K := by rw [eq]; positivity
  have MK : M≤K := by rw [eq]; linarith only [Lp,Sn]
  have LK : L≤K := by rw [eq]; linarith only [M0,Sn]
  have SK : S₀≤K := by rw [eq]; linarith only [M0,Lp]
  have estimates :=
    the_actual_fixed_alpha_corotating_graph_with_its_true_negative_time_leg_needs_only_two_height_jets_for_its_exact_induced_scalar
      G u O Oo us δ K dp K0 gS line
      (fun x hx i j=>⟨(gJ x hx i j).1.trans MK,fun k=>⟨((gJ x hx i j).2.1 k).trans MK,
        fun l=>((gJ x hx i j).2.2 k l).trans MK⟩⟩)
      (fun x hx i=>⟨(pJ x hx i).1.trans LK,fun j=>((pJ x hx i).2 j).trans LK⟩)
      sp (fun x hx i j=>(inv x hx i j).trans SK)
  refine ⟨exactMetric,?_⟩
  intro x hx
  rw [actual_native_scalar_curvature_on_same_germ ((Oo.eventually_mem hx).mono exactMetric)]
  exact estimates x hx

#print axioms the_true_original_clock_free_graph_pays_its_own_physical_induced_curvature_on_the_fixed_alpha_room_from_the_two_actual_height_jets
end
end EMClassification.Tod3.C30RSeatFlux
