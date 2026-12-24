import TOD4_GRAPH_APPENDIX_ACTUAL_QUASILINEAR_C1_H2
import TOD4_GRAPH_APPENDIX_ACTUAL_JET_SOURCE_INTEGRABLE_R3
import TOD6_ACTUAL_HORIZON_SAME_BOX_APPENDIX_WEAK_R2
import TOD6_ACTUAL_HORIZON_APPENDIX_UNIFORM_SYMBOL_BOX_R2
import TOD6_HORIZON_APPENDIX_ACTUAL_FLUX_SMOOTH_R2
import TOD6_HORIZON_APPENDIX_ACTUAL_FLUX_P_DERIVATIVE_R3
import TOD6_HORIZON_APPENDIX_SAME_FULL_JET_DISPLAY_R2
import TOD6_HORIZON_APPENDIX_ACTUAL_JET_CHORD

/-! The original C30R event horizon: the lower graph supplied by
the real signed null-area distribution has a C¹,α gradient in
the ordinary chart without changing its representative. The
jet set is contained in the exact smooth Lorentz box. -/
namespace EMClassification
open Set Filter Function MeasureTheory Metric TopologicalSpace Tod4
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators Manifold ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology

namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

set_option maxHeartbeats 2000000 in
theorem actual_box_same_original_graph_C1Holder_and_H2 (D : H.ActualHorizonGraphBox p V)
    (hZero : ∀ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      tsupport φ⊆V →H.actualNullAreaDistribution
        (chronoPast H.g H.timeDirection H.saturatedEnd) φ=0) :
    ∃ R>0,
      (∃ α C : ℝ,0<α ∧ α<1 ∧ 0≤C ∧ ∃ W : SpaceModel→Ix3→ℝ,
        (∀ x∈ball (0:SpaceModel) (R/2),HasFDerivAt D.b (actualGraphDerivativeAssemble W x) x) ∧
        ∀ x∈ball (0:SpaceModel) (R/2),∀ y∈ball (0:SpaceModel) (R/2),∀ i : Ix3,
          |W x i-W y i|≤C*(dist x y)^α) ∧
      (let Ω : Opens SpaceModel := ⟨ball (0:SpaceModel) (R/8),isOpen_ball⟩
       let μ := (volume : Measure SpaceModel).restrict Ω
       ∃ E≥0,∃ W : Ix3→Ix3→Lp ℝ 2 μ,
        (∀ i j,‖W i j‖≤Real.sqrt E) ∧
        ∀ i j φ,SmoothLocalTest Ω φ→
          (∫ x,φ x*W i j x ∂μ)=-(∫ x,chartDirectional (endUnitAxis i) φ x*
            fderiv ℝ D.b x (endUnitAxis j))) := by
  let z := extChartAt STModel p p
  let G := nullFluxBoxMetric (coordTensor H.g p) z D.L
  let Y := fun Q : SpaceModel×ℝ=>fluxBoxFrame 1 (by norm_num) (Q.2,Q.1)
  let X := fun a : SpaceTimeModel=>z+D.L a
  let O := X ⁻¹' (extChartAt STModel p).target
  let U := Y ⁻¹' O
  let π := fun J : ActualGraphFullJet=>(J.1,J.2.1)
  let F := fun (i : Ix3) (J : ActualGraphFullJet)=>horizonAppendixActualFlux G J i
  let Z := fun _ : ActualGraphFullJet=>(0:ℝ)
  have hX : Continuous X := continuous_const.add D.L.continuous
  have hY : Continuous Y := (fluxBoxFrame 1 (by norm_num)).continuous.comp
    (continuous_snd.prodMk continuous_fst)
  have OU : IsOpen U := ((isOpen_extChartAt_target p).preimage hX).preimage hY
  have πc : Continuous π := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hU₀ : (0:SpaceModel×ℝ)∈U := by
    change X (Y 0)∈(extChartAt STModel p).target
    have a : Y 0=0 := (fluxBoxFrame 1 (by norm_num)).map_zero
    rw [a]
    simpa only [X,map_zero,add_zero] using mem_extChartAt_target p
  have hg := fun i j=>horizon_actual_affineMetric_smooth_on_written_domain H.g H.g_smooth p z D.L i j
  have hd (x : SpaceTimeModel) (hx : x∈O) : (G x).det<0 :=
    nullArea_affineMetric_det_negative _ _ _ _ (actualWritten_lorentz_det_negative H.g H.lorentz p hx)
  have coeff := horizon_appendix_actual_coefficient_smooth G hg hd
  have smooth (i : Ix3) : ContDiffOn ℝ ∞ (F i) (π ⁻¹' U) :=
    horizon_appendix_actual_flux_contDiffOn G coeff.1 coeff.2 i
  obtain ⟨d₀,hd₀,U₀⟩ := Metric.mem_nhds_iff.1 (OU.mem_nhds hU₀)
  obtain ⟨dw,hdw,hweak⟩ := D.actual_box_appendix_weak hZero
  obtain ⟨de,hde,c,hc,hell⟩ := D.actual_box_uniform_appendix_symbol
  let δ := min dw (min de d₀)
  have hδ : 0<δ := lt_min hdw (lt_min hde hd₀)
  have DW : δ≤dw := min_le_left _ _
  have DE : δ≤de := (min_le_right _ _).trans (min_le_left _ _)
  have DO : δ≤d₀ := (min_le_right _ _).trans (min_le_right _ _)
  let d := δ/(2*((D.C:ℝ)+1))
  let T := δ/2
  have dpos : 0<d := div_pos hδ (by positivity)
  have tpos : 0<T := by dsimp only [T]; positivity
  have dT : d≤T := by
    dsimp only [d,T]
    rw [←div_div]
    apply div_le_self (by positivity)
    exact le_add_of_nonneg_left D.C.coe_nonneg
  have Cd : (D.C:ℝ)*d≤T := by
    dsimp only [d,T]
    rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0<2*((D.C:ℝ)+1))]
    nlinarith only [hδ]
  have t₀ : T<δ := by dsimp only [T]; linarith only [hδ]
  let K := closedBall (0:SpaceModel) d ×ˢ (Icc (-T) T ×ˢ closedBall (0:SpaceModel) (3*(D.C:ℝ)))
  have Kc : IsCompact K := (isCompact_closedBall _ _).prod
    (isCompact_Icc.prod (isCompact_closedBall _ _))
  have jet (x : SpaceModel) (hx : x∈closedBall (0:SpaceModel) d) :
      actualGraphFullJetDisplay D.b x∈K := by
    have A := D.lip.dist_le_mul x 0
    rw [D.center,Real.dist_eq,sub_zero,dist_zero_right] at A
    have B : ‖x‖≤d := by simpa only [mem_closedBall,dist_zero_right] using hx
    have C := (A.trans (mul_le_mul_of_nonneg_left B D.C.coe_nonneg)).trans Cd
    rw [←horizon_appendix_same_full_jet_display]
    exact ⟨hx,abs_le.mp C,by
      simpa only [mem_closedBall,dist_zero_right] using horizon_appendix_actual_jet_gradient_norm D.b D.lip x⟩
  have proj (J : ActualGraphFullJet) (hJ : J∈K) : ‖π J‖≤T := by
    rw [show ‖π J‖=max ‖J.1‖ |J.2.1| by rw [Prod.norm_def,Real.norm_eq_abs]]
    have a : ‖J.1‖≤d := by simpa only [mem_closedBall,dist_zero_right] using hJ.1
    exact max_le (a.trans dT) (abs_le.mpr hJ.2.1)
  have hKU : K⊆π ⁻¹' U := by
    intro J hJ
    apply U₀
    rw [mem_ball,dist_zero_right]
    exact (proj J hJ).trans_lt (t₀.trans_le DO)
  have dif (i : Ix3) (J : ActualGraphFullJet) (hJ : J∈K) : DifferentiableAt ℝ (F i) J :=
    ((smooth i).contDiffAt ((OU.preimage πc).mem_nhds (hKU hJ))).differentiableAt (by simp)
  have df (i : Ix3) : ContinuousOn (fderiv ℝ (F i)) K :=
    ((smooth i).continuousOn_fderiv_of_isOpen (OU.preimage πc) (by simp)).mono hKU
  have ell (J : ActualGraphFullJet) (hJ : J∈K) (a : SpaceModel) :
      c*‖a‖^2≤∑ i : Ix3,(∑ j : Ix3,fderiv ℝ (F i) J (0,0,endUnitAxis j)*a j)*a i := by
    have H' := hell (π J) (by
      rw [mem_closedBall,dist_zero_right]
      exact (proj J hJ).trans (t₀.le.trans DE)) a
    have E (i j : Ix3) : fderiv ℝ (F i) J (0,0,endUnitAxis j)=horizonPhysicalGraphA G J.1 i J.2.1 j :=
      horizon_appendix_actual_flux_p_column G J.1 J.2.1 J.2.2 i j (dif i J hJ)
    simp_rw [E]
    exact H'
  let R := min (d/4) 1
  have Rpos : 0<R := lt_min (by positivity) zero_lt_one
  have RR : R≤1 := min_le_right _ _
  have Rd : 3*R<d := by
    have H := min_le_left (d/4) (1:ℝ)
    linarith only [H,dpos]
  have chord (k : Ix3) (h : ℝ) (_hp : 0 < |h|) (hs : |h|<R) :
      ∀ᵐ x ∂(volume : Measure SpaceModel),x∈closedBall (0:SpaceModel) (2*R)→
      ∀ t∈Icc (0:ℝ) 1,actualGraphOriginalChord D.b (endUnitAxis k) h x t∈K := by
    apply Eventually.of_forall
    intro x hx t ht
    have b : ‖x‖≤2*R := by simpa only [mem_closedBall,dist_zero_right] using hx
    have X' : x∈closedBall (0:SpaceModel) d := closedBall_subset_closedBall (by linarith only [Rd,Rpos]) hx
    have Y' : x+h • endUnitAxis k∈closedBall (0:SpaceModel) d := by
      rw [mem_closedBall,dist_zero_right]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,horizon_appendix_endUnitAxis_norm,mul_one]
      linarith only [b,hs,Rd]
    have cv : Convex ℝ K := (convex_closedBall _ _).prod ((convex_Icc _ _).prod (convex_closedBall _ _))
    exact cv (jet x X') (jet _ Y') (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have fI (i : Ix3) : IntegrableOn (fun x=>F i (actualGraphFullJetDisplay D.b x)) (closedBall 0 d) volume :=
    actualGraph_original_jet_compose_integrableOn D.b D.lip.continuous (F i) K Kc
      ((smooth i).continuousOn.mono hKU) 0 d jet
  have w (φ : SpaceModel→ℝ) (hφ : ContDiff ℝ ∞ φ) (hst : tsupport φ⊆ball 0 d) :
      (∫ x,stationaryGraphWeakIntegrand
        (fun x i=>F i (actualGraphFullJetDisplay D.b x)) (fun x=>Z (actualGraphFullJetDisplay D.b x)) φ x)=0 := by
    have h := hweak φ hφ (hst.trans (ball_subset_ball (dT.trans (t₀.le.trans DW))))
    simpa only [stationaryGraphWeakIntegrand,F,Z,zero_mul,add_zero,←horizon_appendix_same_full_jet_display] using h
  have dz : (fderiv ℝ Z)=(fun _ : ActualGraphFullJet=>(0 : ActualGraphFullJet→L[ℝ]ℝ)) :=
    funext (fun J=>(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) J).fderiv)
  have dzc : ContinuousOn (fderiv ℝ Z) K := by rw [dz]; exact continuousOn_const
  have H := actualGraph_quasilinear_local_C1_and_H2
    F Z D.b D.C D.lip 0 R d c Rpos RR Rd hc K Kc dif df
    (fun _ _=>differentiableAt_const _) dzc ell
    chord fI (integrable_zero _ _ _) w
  exact ⟨R,Rpos,H⟩

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.actual_box_same_original_graph_C1Holder_and_H2
