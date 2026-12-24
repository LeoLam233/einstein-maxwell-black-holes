import C30RLead14TrueStationaryLimitGlueR2
import C30RLead14LocalRealWeakRoomR2

namespace EMClassification.Tod4
open Set Filter Function Metric MeasureTheory TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section

variable {B : Type*} [TopologicalSpace B]

theorem c30rLead14_the_original_stationary_jet_pressure_reads_the_same_normalized_clock
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A) (s : ℝ)
    (p : B) (u : SpaceModel→ℝ) (y : SpaceModel) :
    actualGraphNativeFullJetPressure (D.metricAt s p) (actualGraphFullJetDisplay u y)=
      stationaryGraphPressure (D.metricAt s p) (actualGraphVerticalPhysicalSlope u)
        (actualFillingNativeADMRead p y) := by
  let p₀ : SpaceModel := (actualGraphFullJetDisplay u y).2.2
  change stationaryGraphPressure (D.metricAt s p) (fun _ i=>p₀ i)
    (actualAxisRepack.symm (u y,y))=_
  unfold stationaryGraphPressure ActualFillingNativeADMAtlas.metricAt
  simp only [actualFillingNativeADMRead,actualGraphVerticalPhysicalSlope,
    ContinuousLinearEquiv.apply_symm_apply,p₀,actualGraphFullJetDisplay]

private theorem c30rTod5_same_native_ADM_jet_middle_slot
    (u : SpaceModel→ℝ) (y : SpaceModel) :
    (actualGraphFullJetDisplay u y).2.1=u y := rfl

attribute [local irreducible] ActualFillingNativeADMAtlas.metricAt actualGraphFullJetDisplay
  actualGraphNativeFullJetEvent actualGraphNativeFullJetPressure

set_option maxHeartbeats 0 in
/-- Once the actual finite heights enter a single compact physical
pressure chamber, the sparse old chart is enough for R11. The genuine
finite weak tests come from the same globally registered old residual.
Returning the limit in this very chart produces the actual old
spacelike maximal germ, without an alternate metric or an imposed
sequence of C² derivatives. -/
theorem c30rLead14_the_true_compact_stationary_graph_sequence_in_its_native_R11_room_supplies_a_smooth_limit_germ
    [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (p : B) (x : SpaceModel) (f : ℕ→B→ᵇℝ) (t : ℕ→ℝ) (s : ℝ)
    (C : ∀ n q,ContDiffOn ℝ 2 ((f n)∘(A.chart q).symm) (A.chart q).target)
    (P : ∀ n,D.pressureAdmissible (t n) (f n))
    (Z : ∀ n,actualFillingCompactADMPhysicalResidual A D (t n) (f n)=0)
    (U : Set (ℝ×SpaceTimeModel)) (Uo : IsOpen U)
    (O : Opens ActualGraphParameterJet)
    (gS : let G := fun r=>D.metricAt r p
      ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) U)
    (gN : ∀ z∈U,(D.metricAt z.1 p z.2).det<0)
    (gSym : ∀ z∈U,(D.metricAt z.1 p z.2).transpose=D.metricAt z.1 p z.2)
    (gLorentz : ∀ z∈U,∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt z.1 p z.2) a b=graphMinkowskiPair (L a) (L b))
    (EV : MapsTo actualGraphNativeFullJetParameterEvent O U)
    (press : ∀ q∈O,0<actualGraphNativeFullJetPressure (D.metricAt q.1 p) q.2)
    (T : SpaceTimeModel) (S : Set ℝ) (Sc : IsCompact S) (tS : ∀ n,t n∈S) (sS : s∈S)
    (ts : Tendsto t atTop (𝓝 s))
    (K : Set ActualGraphFullJet) (Kc : IsCompact K) (Kv : Convex ℝ K) (KO : S×ˢK⊆O)
    (L : NNReal) (R d d₁ B₀ : ℝ)
    (R₀ : 0<R) (R₁ : R≤1) (wide : 3*R<d) (buffer : d<d₁)
    (inChart : ball x d₁⊆(A.chart p).target)
    (lips : ∀ n,LipschitzOnWith L ((f n)∘(A.chart p).symm) (ball x d₁))
    (hB : ∀ n y,y∈closedBall x d → |f n ((A.chart p).symm y)|≤B₀)
    (Kread : ∀ n,MapsTo (actualGraphFullJetDisplay ((f n)∘(A.chart p).symm)) (closedBall x d) K) :
    Nonempty (C30RLead14PhysicalStationaryLimitGerm A D s f p x) := by
  let G := fun r=>D.metricAt r p
  let a := fun n=>f n∘(A.chart p).symm
  let Ω : Opens SpaceModel := ⟨(A.chart p).target,(A.chart p).open_target⟩
  have rough (n : ℕ) : ContDiffOn ℝ 1 (a n) (ball x d₁) :=
    ((C n p).mono inChart).of_le (by norm_num)
  have weak (n : ℕ) (φ : SpaceModel→ℝ) (φs : ContDiff ℝ ∞ φ) (φB : tsupport φ⊆ball x d) :
      (∫ y,stationaryGraphWeakIntegrand
        (fun y i=>actualGraphVerticalFrozenJetFlux (G (t n)) i.succ (actualGraphFullJetDisplay (a n) y))
        (actualGraphVerticalOriginalLowerSource (G (t n))∘actualGraphFullJetDisplay (a n)) φ y)=0 := by
    let W := D.registerSameHeight (t n) (f n) (C n) (P n)
    have e₀ : W.residual=actualFillingCompactADMPhysicalResidual A D (t n) (f n) := by
      funext y
      rw [W.residual_reads_actual_written y y (A.memSource y)] <;> rfl
    have e : W.residual=0 := e₀.trans (Z n)
    obtain ⟨_,_,_,_,h⟩ := actualFilling_the_same_compact_ADM_physical_zero_pays_the_original_full_jet_weak_law
      A D (t n) (f n) (C n) (P n) e p
    have cmp : HasCompactSupport φ := (isCompact_closedBall x d).of_isClosed_subset
      (isClosed_tsupport φ) (φB.trans ball_subset_closedBall)
    exact h φ ⟨φs,cmp,φB.trans ((ball_subset_ball buffer.le).trans inChart)⟩
  obtain ⟨r,w,rM,wC,wK,wLaw⟩ :=
    c30rLead14_local_lorentz_graphs_produce_their_own_smooth_moving_limit G U O gS gN gSym gLorentz
      EV press T S Sc t s tS sS ts K Kc Kv KO a L x R d d₁ B₀ R₀ R₁ wide buffer lips rough hB Kread weak
  let W := interior (closedBall x (R/4))
  have W0 : x∈W := by
    unfold W
    rw [interior_closedBall _ (div_ne_zero R₀.ne' (by norm_num))]
    exact mem_ball_self (by positivity)
  let Vs : Set SpaceTimeModel := (fun z : SpaceTimeModel=>(s,z)) ⁻¹' U
  let Os : Opens ActualGraphFullJet := ⟨(fun z : ActualGraphFullJet=>(s,z)) ⁻¹' (O : Set ActualGraphParameterJet),
    O.isOpen.preimage (continuous_const.prodMk continuous_id)⟩
  have gSs (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>G s z i j) Vs :=
    (gS i j).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ X=>X)
  have F := actualGraph_the_true_tilted_frozen_flux_and_lower_time_source_are_smooth_on_its_own_admissible_full_jet
    (G s) Vs Os gSs (fun z H=>gN _ H) (fun z H=>EV H) (fun z H=>press _ H)
  refine ⟨⟨W,isOpen_interior,W0,w,wC,?_,?_,?_⟩⟩
  · intro z J
    refine ⟨r,fun _=>(A.chart p).symm z,rM.tendsto_atTop,tendsto_const_nhds,?_⟩
    have v := ((wLaw z J).2 (fun _=>z) tendsto_const_nhds).1
    let value : ActualGraphFullJet→ℝ := fun X=>X.2.1
    have valC : Continuous value := continuous_fst.comp continuous_snd
    have read := valC.continuousAt.tendsto.comp v
    have cur : value ∘ (fun n=>actualGraphFullJetDisplay (a (r n)) z)=
        (fun n=>(f (r n)) ((A.chart p).symm z)) :=
      funext (fun n=>c30rTod5_same_native_ADM_jet_middle_slot (a (r n)) z)
    have dst : value (actualGraphFullJetDisplay w z)=w z :=
      c30rTod5_same_native_ADM_jet_middle_slot w z
    change Tendsto (value ∘ (fun n=>actualGraphFullJetDisplay (a (r n)) z))
      atTop (𝓝 (value (actualGraphFullJetDisplay w z))) at read
    rw [cur,dst] at read
    exact read
  · intro z J
    have tp : 0<actualGraphNativeFullJetPressure (D.metricAt s p) (actualGraphFullJetDisplay w z) :=
      press (s,actualGraphFullJetDisplay w z) (KO ⟨sS,wK J⟩)
    exact lt_of_lt_of_eq tp
      (c30rLead14_the_original_stationary_jet_pressure_reads_the_same_normalized_clock A D s p w z)
  · intro z J
    have wS : ContDiffAt ℝ 2 w z := (wC.contDiffAt (isOpen_interior.mem_nhds J)).of_le (by simp)
    have w₁ : DifferentiableAt ℝ w z := wS.differentiableAt (by norm_num)
    have w₂ : DifferentiableAt ℝ (fderiv ℝ w) z :=
      (wS.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
    have inside : actualGraphFullJetDisplay w z∈Os := KO ⟨sS,wK J⟩
    have Fd (i : Ix3) : DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux (G s) i.succ)
        (actualGraphFullJetDisplay w z) :=
      ((F.1 i.succ).contDiffAt (Os.isOpen.mem_nhds inside)).differentiableAt (by simp)
    let Fz : Ix3→ActualGraphFullJet→ℝ := fun i=>actualGraphVerticalFrozenJetFlux (G s) i.succ
    let q : ActualGraphFullJet := actualGraphFullJetDisplay w z
    let lhs : ℝ := ∑ i : Ix3,chartDirectional (endUnitAxis i) (Fz i∘actualGraphFullJetDisplay w) z
    let S₀ := actualGraphVerticalOriginalLowerSource (G s)
    have low : S₀ q=0 :=
      actualFilling_native_ADM_original_lower_time_source_vanishes_on_the_same_full_jet A D s p q
    have eq : actualGraphTiltedWrittenJetResidual Fz S₀ q (graphCoreHessian w z)=lhs-S₀ q :=
      actualGraph_true_tilted_jet_residual_reads_original_nonstationary_equation Fz S₀ w z w₁ w₂ Fd
    have res : actualGraphTiltedWrittenJetResidual Fz S₀ q (graphCoreHessian w z)=0 :=
      (wLaw z J).1
    have H : lhs-S₀ q=0 := eq.symm.trans res
    change lhs=0
    exact (sub_zero lhs).symm.trans ((congrArg (fun l : ℝ=>lhs-l) low).symm.trans H)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_the_true_compact_stationary_graph_sequence_in_its_native_R11_room_supplies_a_smooth_limit_germ
