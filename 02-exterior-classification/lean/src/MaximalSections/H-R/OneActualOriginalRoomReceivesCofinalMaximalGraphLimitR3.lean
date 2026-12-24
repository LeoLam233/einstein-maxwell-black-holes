import C30RTod5TrueUnchangedRoomReceivesEachFilledWeakGraphR6
import C30RTod5NativeSharpR11FluxReadsOriginalR2
import C30RTod5TheActualOldStationaryFluxIsOriginalMaximality

namespace EMClassification.Tod4
open Set Filter Function Metric MeasureTheory TopologicalSpace Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

private theorem c30rTod5_native_old_source_is_exactly_the_one_parameter_sharp_metric
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) : c30rGSharpFromOriginal D Q p 1=c30rSourceMetric D p := by
  have lam : c30rSourceLambda 1=0 := by norm_num [c30rSourceLambda]
  have dens (y : M) : actualPhysicalD H Q.a Q.b Q.ψ 1 y=1 := by
    simp [actualPhysicalD,actualPhysicalChi,denominator]
  funext z
  have ratio : c30rSourceL D Q p 1 z=1 := by
    unfold c30rSourceL
    rw [lam]
    simp [dens]
  unfold c30rGSharpFromOriginal horizontalSharpMetric horizontalSharpBase
  rw [ratio,lam,dens]
  simp [sharpC,sharpQ]

private theorem c30rTod5_same_stationary_native_full_pressure_is_actual_height_pressure
    (G : Cov2) (u : SpaceModel→ℝ) (x : SpaceModel) :
    actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay u x)=
      stationaryGraphPressure G (c30rHeightSlope u) (c30rHeightPoint u x) := by
  have e : (actualAxisRepack (c30rHeightPoint u x)).2=x := c30rHeightPoint_spatial u x
  unfold actualGraphNativeFullJetPressure stationaryGraphPressure c30rHeightSlope
  simp only [actualGraphFullJetDisplay,actualGraphNativeFullJetEvent,c30rHeightPoint,ContinuousLinearEquiv.apply_symm_apply]
  have coord (i : Ix3) : (horizonWrittenDualVector (fderiv ℝ u x)) i=
      (fderiv ℝ u x) (endUnitAxis i) := by
    unfold horizonWrittenDualVector
    rw [endUnitAxis_basis]
  simp only [coord]

set_option maxHeartbeats 0 in
/-- The actual equations on different genuine fills generate an original
smooth maximal limit in ONE stationary source room. Only the true local
uniform chamber and height prices are paid by the geometric part of
the manuscript. Each original weak test is inherited from the matching
actual unprojected solution on its respective filling. All moving jet
convergence and the original curvature equation concern the very same
limiting height; no common filled manifold and no independent limit
equation are supplied. In the s=1 application no f<1 is used. -/
theorem c30rTod5_the_cofinal_true_filled_solutions_generate_a_smooth_limit_with_its_genuine_original_normal_divergence
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H) (p : C30RBase H)
    (Y : ℕ→Type*) [∀ n,TopologicalSpace (Y n)] [∀ n,T2Space (Y n)] [∀ n,ChartedSpace SpaceModel (Y n)]
    [∀ n,IsManifold CutModel ∞ (Y n)]
    (A : ∀ n,ActualSpatialMetricAtlas (Y n)) (F : ∀ n,ActualFillingNativeADMAtlas (A n))
    (center : ∀ n,Y n) (t : ℕ→ℝ) (s : ℝ) (ss : s∈Icc (0:ℝ) 1) (ts : Tendsto t atTop (𝓝 s))
    (h : ∀ n,Y n→ᵇℝ) (write : ℕ→SpaceModel→ℝ)
    (smoothFill : ∀ n q,ContDiffOn ℝ 2 (h n∘((A n).chart q).symm) ((A n).chart q).target)
    (pFill : ∀ n,(F n).pressureAdmissible (t n) (h n))
    (zFill : ∀ n,actualFillingCompactADMPhysicalResidual (A n) (F n) (t n) (h n)=0)
    (U : Set (ℝ×SpaceTimeModel)) (Uo : IsOpen U) (O : Opens ActualGraphParameterJet)
    (I : Set ℝ) (Ic : IsCompact I) (inI : ∀ n,t n∈I) (sI : s∈I)
    (K : Set ActualGraphFullJet) (Kc : IsCompact K) (Kv : Convex ℝ K) (KO : I×ˢK⊆O)
    (T : SpaceTimeModel) (L : NNReal) (x : SpaceModel)
    (R d d₁ B : ℝ) (R0 : 0<R) (R1 : R≤1) (wide : 3*R<d) (buffer : d<d₁)
    (lips : ∀ n,LipschitzOnWith L (write n) (ball x d₁))
    (height : ∀ n y,y∈closedBall x d→|write n y|≤B)
    (jets : ∀ n,MapsTo (actualGraphFullJetDisplay (write n)) (closedBall x d) K)
    (source : ∀ y∈ball x d₁,c30rInsideSource H p (actualAxisRepack.symm (0,y)))
    (chart : ∀ n,ball x d₁⊆((A n).chart (center n)).target)
    (readH : ∀ n,EqOn (write n) (h n∘((A n).chart (center n)).symm) (ball x d₁)) :
    let G := fun a=>c30rGSharpFromOriginal D Q p a
    (∀ n a y,y∈ball x d₁→G (t n) (actualAxisRepack.symm (a,y))=
      (F n).metricAt (t n) (center n) (actualAxisRepack.symm (a,y))) →
    (∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) U) →
    (∀ z∈U,(G z.1 z.2).det<0) →
    (∀ z∈U,(G z.1 z.2).transpose=G z.1 z.2) →
    (∀ z∈U,∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (G z.1 z.2) a b=graphMinkowskiPair (J a) (J b)) →
    MapsTo actualGraphNativeFullJetParameterEvent O U →
    (∀ q∈O,0<actualGraphNativeFullJetPressure (G q.1) q.2) →
    (s=1 ∨ ∀ y∈ball x d₁,∀ w : SpaceModel→ℝ,c30rOriginalF H (c30rLocalGraphInSpacetime D p w y)<1) →
    let V := interior (closedBall x (R/4))
    ∃ (r : ℕ→ℕ) (w : SpaceModel→ℝ), StrictMono r ∧ ContDiffOn ℝ ∞ w V ∧ ∀ y∈V,
      c30rTrueSharpGraphEquation (G s) w y ∧
      0<stationaryGraphPressure (G s) (c30rHeightSlope w) (c30rHeightPoint w y) ∧
      ∀ a : ℕ→SpaceModel,Tendsto a atTop (𝓝 y)→
        Tendsto (fun n=>actualGraphFullJetDisplay (write (r n)) (a n)) atTop
          (𝓝 (actualGraphFullJetDisplay w y)) ∧
        Tendsto (fun n=>c30rLead14SignedLapseAtJointJet G T
          (t (r n),actualGraphFullJetDisplay (write (r n)) (a n))) atTop
          (𝓝 (c30rLead14SignedLapseAtJointJet G T (s,actualGraphFullJetDisplay w y))) := by
  intro G readG gS gN gSym gLor EV pres regular V
  have Vsub : V⊆ball x d₁ := interior_subset.trans
    (closedBall_subset_ball (by linarith only [R0,wide,buffer]))
  have rough (n : ℕ) : ContDiffOn ℝ 1 (write n) (ball x d₁) :=
    (((smoothFill n _).mono (chart n)).congr (readH n)).of_le (by norm_num)
  have weak (n : ℕ) (φ : SpaceModel→ℝ) (CS : ContDiff ℝ ∞ φ) (supp : tsupport φ⊆ball x d) :
      (∫ y,stationaryGraphWeakIntegrand
        (fun y i=>actualGraphVerticalFrozenJetFlux (G (t n)) i.succ (actualGraphFullJetDisplay (write n) y))
        (actualGraphVerticalOriginalLowerSource (G (t n))∘actualGraphFullJetDisplay (write n)) φ y)=0 := by
    have φc : HasCompactSupport φ :=
      (isCompact_closedBall x d).of_isClosed_subset (isClosed_tsupport φ) (supp.trans ball_subset_closedBall)
    let g : Cov2 := G (t n)
    let w : SpaceModel→ℝ := write n
    let q := center n
    have m : ∀ a y,y∈ball x d₁→g (actualAxisRepack.symm (a,y))=
        (F n).metricAt (t n) q (actualAxisRepack.symm (a,y)) := readG n
    have checked := c30rTod5_the_unchanged_original_room_receives_the_true_weak_Maximal_equation_from_each_filling
      (A n) (F n) (t n) q (h n) (smoothFill n) (pFill n) (zFill n)
      (ball x d₁) isOpen_ball (chart n) g w (readH n) m
    have sub : tsupport φ⊆ball x d₁ := supp.trans (ball_subset_ball buffer.le)
    exact checked.2 φ CS φc sub
  obtain ⟨r,w,rM,wC,wK,wL⟩ :=
    c30rLead14_local_lorentz_graphs_produce_their_own_smooth_moving_limit G U O gS gN gSym gLor
      EV pres T I Ic t s inI sI ts K Kc Kv KO write L x R d d₁ B R0 R1 wide buffer lips rough height jets weak
  let timeEvent : SpaceTimeModel→ℝ×SpaceTimeModel := fun y=>(s,y)
  let timeJet : ActualGraphFullJet→ActualGraphParameterJet := fun y=>(s,y)
  let U₀ : Set SpaceTimeModel := timeEvent ⁻¹' U
  let O₀ : Opens ActualGraphFullJet := ⟨timeJet ⁻¹' (O : Set ActualGraphParameterJet),
    O.isOpen.preimage (continuous_const.prodMk continuous_id)⟩
  let coeff (i j : Ix4) : ℝ×SpaceTimeModel→ℝ := fun z=>G z.1 z.2 i j
  have gS₀' (i j : Ix4) : ContDiffOn ℝ ∞ (coeff i j ∘ timeEvent) U₀ :=
    ContDiffOn.comp (gS i j) (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h=>h)
  have gS₀ (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>G s z i j) U₀ := gS₀' i j
  have ed (q : SpaceTimeModel) (Q : q∈U₀) : (G s q).det<0 := gN (timeEvent q) Q
  have ep (q : ActualGraphFullJet) (Q : q∈O₀) :
      0<actualGraphNativeFullJetPressure (G s) q := pres (timeJet q) Q
  have ev : MapsTo actualGraphNativeFullJetEvent O₀ U₀ := fun q Q=>EV Q
  have F := actualGraph_the_true_tilted_frozen_flux_and_lower_time_source_are_smooth_on_its_own_admissible_full_jet
    (G s) U₀ O₀ gS₀ ed ev ep
  refine ⟨r,w,rM,wC,?_⟩
  intro y YV
  have W : actualGraphFullJetDisplay w y∈O₀ := KO ⟨sI,wK YV⟩
  have pH : 0<stationaryGraphPressure (G s) (c30rHeightSlope w) (c30rHeightPoint w y) := by
    have p' : 0<actualGraphNativeFullJetPressure (G s) (actualGraphFullJetDisplay w y) := ep _ W
    exact (c30rTod5_same_stationary_native_full_pressure_is_actual_height_pressure (G s) w y) ▸ p'
  have inOriginal : c30rInsideSource H p (c30rHeightPoint w y) := by
    have Q := source y (Vsub YV)
    change (actualAxisRepack (actualAxisRepack.symm (0,y))).2∈_ at Q
    change (actualAxisRepack (actualAxisRepack.symm (w y,y))).2∈_
    rw [ContinuousLinearEquiv.apply_symm_apply] at Q ⊢
    exact Q
  have w₂ : ContDiffAt ℝ 2 w y := (wC.contDiffAt (isOpen_interior.mem_nhds YV)).of_le (by simp)
  have wd := w₂.differentiableAt (by norm_num)
  have dd := (w₂.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have Dflux (i : Ix4) : DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux (G s) i)
        (actualGraphFullJetDisplay w y) :=
    ((F.1 i).contDiffAt (O₀.isOpen.mem_nhds W)).differentiableAt (by simp)
  have flux : (∑ i : Ix3,fderiv ℝ (c30rPulledSpatialFlux (G s) w i) y (endUnitAxis i))=0 :=
    c30rTod5_the_actual_R11_classical_limit_jet_reads_its_true_original_stationary_spatial_flux
      D Q p s w y (source y (Vsub YV)) w₂ Dflux (wL y YV).1
  refine ⟨?_,pH,(wL y YV).2⟩
  unfold c30rTrueSharpGraphEquation
  rcases regular with one|f
  · have original : G s=c30rSourceMetric D p :=
      (congrArg (fun a=>G a) one).trans
        (c30rTod5_native_old_source_is_exactly_the_one_parameter_sharp_metric D Q p)
    have oldP : 0<stationaryGraphPressure (c30rSourceMetric D p) (c30rHeightSlope w) (c30rHeightPoint w y) :=
      original ▸ pH
    have oldF : (∑ i : Ix3,fderiv ℝ (c30rPulledSpatialFlux (c30rSourceMetric D p) w i) y (endUnitAxis i))=0 :=
      original ▸ flux
    rw [original]
    rw [(c30rTod5_the_unchanged_original_metric_reads_its_own_stationary_R11_spatial_flux_as_the_genuine_normal_divergence
      D Q p w y wd dd inOriginal oldP).2,oldF,zero_div]
  · rw [(c30rTrueFourDivergenceIsOwnGraphFlux D Q p s ss w y wd dd inOriginal (f y (Vsub YV) w) pH).2,
      flux,zero_div]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_cofinal_true_filled_solutions_generate_a_smooth_limit_with_its_genuine_original_normal_divergence
