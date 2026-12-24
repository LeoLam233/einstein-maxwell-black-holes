import TOD4_S1_ACTUAL_ORIGINAL_ROUGH_CUT_TO_SAME_PHYSICAL_UNIT_GERM_R6
import TOD4_S1_ACTUAL_FINITE_ORIGINAL_NATIVE_COVER_ONE_AUXILIARY_CLOCK_R3
import TOD4_S1_ACTUAL_GLOBAL_SAME_CLOCK_TRUE_COMPACT_PHASE_HALF_LINE

open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold Interval ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- One actual local normal writing of the same compact rough cut arc.
The curve, original observer, and old cut are fixed before any window.
No null phase, auxiliary arclength, or chosen reparametrization is input. -/
structure ActualS1SameOldCutNativeRoughWindow
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (γ : ℝ→M) (t : ℝ) where
  p : M
  O : Set SpaceTimeModel
  into : O⊆(extChartAt STModel p).target
  z : SpaceTimeModel
  A : ActualChartIVP (coordTensor H.g p) O z
  B : ActualNormalBox A
  C : ChartCone (coordTensor H.g p) O (writtenTime H.timeDirection p)
  CV : ChartCone (coordTensor H.g p) O (writtenTime V p)
  spray : RegularSpray (coordTensor H.g p) O
  auxC : ContinuousOn (H.originalAuxiliaryNullMetric V p) O
  timeC : ContinuousOn (writtenTime H.timeDirection p) O
  a : ℝ
  b : ℝ
  a0 : 0≤a
  mid : t∈Ioo a b
  source : ∀ s∈Icc a b,γ s∈(extChartAt STModel p).source
  rough : ChartLipschitzCausalTrace (coordTensor H.g p) (writtenTime H.timeDirection p)
    z B.r ((extChartAt STModel p)∘γ) a b
  distinct : ∀ s∈Ioo a b,γ a≠γ s

set_option maxHeartbeats 1000000 in
/-- Starting with ordinary time windows of the same compact old cut,
the original physical auxiliary density has one global integral
clock, and the same old curve really lifts to a complete unit null
half-orbit. The normal windows may be in charts absent from the finite
clock cover; the physical auxiliary density transports exactly. -/
theorem ClassificationInput.actualS1_one_global_original_clock_lifts_same_old_cut_rough_half_line
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (K : Set M) (KT : ∀ x∈K,H.g x (V x) (V x)<0)
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (γ : ℝ→M) (C : Continuous γ)
    (base : ∀ s≥0,γ s∈K)
    (old : ∀ s≥0,γ s∈closure (range H.cut.inclusion))
    {I : Type*} [Fintype I] (p : I→M) (U : I→Set ℝ) (Uo : ∀ i,IsOpen (U i))
    (cover : ∀ s>0,∃ i,s∈U i)
    (src : ∀ i t,t∈U i→γ t∈(extChartAt STModel (p i)).source)
    (W : I→Set SpaceTimeModel)
    (into : ∀ i,MapsTo ((extChartAt STModel (p i))∘γ) (U i) (W i))
    (aux : ∀ i,ContinuousOn (H.originalAuxiliaryNullMetric V (p i)) (W i))
    (lip : ∀ i,∃ L : NNReal,LipschitzOnWith L ((extChartAt STModel (p i))∘γ) (U i))
    (m G : ℝ) (m0 : 0<m) (mG : m≤G)
    (speed : ∀ᵐ s ∂(volume : Measure ℝ),∀ i,s∈U i→
      let e := (extChartAt STModel (p i))∘γ
      let v := Real.sqrt (H.originalAuxiliaryNullMetric V (p i) (e s) (deriv e s) (deriv e s))
      m≤v ∧ v≤G)
    (window : ∀ t>0,Nonempty (ActualS1SameOldCutNativeRoughWindow H V γ t)) :
    ∃ ρ F ψ : ℝ→ℝ,Measurable ρ ∧ F 0=0 ∧ StrictMono F ∧
      (∀ s,ψ (F s)=s) ∧ (∀ s,F (ψ s)=s) ∧
      (∀ a b,a≤b→F b-F a=∫ s in a..b,ρ s) ∧
      ∃ c : ℝ→M×SpaceTimeModel,
        (∀ t≥0,(c t).1=γ (ψ (t+1))) ∧
        (∀ t≥0,H.OriginalNormalizedNullAt V c t) ∧
        (∀ t≥0,(⟨c t⟩ : OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase V K) := by
  let e := fun i=>(extChartAt STModel (p i))∘γ
  obtain ⟨ρ,ρM,eqρ,F0,FM,Fdiff,ψ,ψL,L,R,_⟩ :=
    H.actualS1_finite_original_native_cover_produces_one_actual_auxiliary_clock
      V p U Uo γ C src W into aux lip m G m0 mG speed
  let F := fun t=>∫ s in (0:ℝ)..t,ρ s
  refine ⟨ρ,F,ψ,ρM,F0,FM,L,R,Fdiff,?_⟩
  apply H.actualS1_global_same_clock_feeds_original_compact_phase_half_line V γ K F ψ FM F0 R
  intro t T
  obtain ⟨D⟩ := window t T
  let E := extChartAt STModel D.p
  let q := E∘γ
  have p₀ (s : ℝ) (S : s∈Icc D.a D.b) : E.symm (q s)=γ s := E.left_inv (D.source s S)
  have p₁ (s : ℝ) (S : s∈Icc D.a D.b) : 0≤s := D.a0.trans S.1
  have G (s : ℝ) (S : s∈Ioo D.a D.b) : q D.a≠q s := by
    intro eq
    apply D.distinct s S
    rw [←p₀ D.a (left_mem_Icc.mpr (D.mid.1.le.trans D.mid.2.le)),←p₀ s (Ioo_subset_Icc_self S),eq]
  have aeD (i : I) : ∀ᵐ s ∂(volume : Measure ℝ),s∈U i→DifferentiableAt ℝ (e i) s := by
    obtain ⟨k,h⟩ := lip i
    exact Tod4.actualS1_same_native_chart_return_times_ae_differentiable (e i) (U i) (Uo i) k h
  have ρq : ∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo D.a D.b→
      ρ s=Real.sqrt (H.originalAuxiliaryNullMetric V D.p (q s) (deriv q s) (deriv q s)) := by
    filter_upwards [eqρ,ae_all_iff.mpr aeD] with s P J S
    obtain ⟨i,I⟩ := cover s (D.a0.trans_lt S.1)
    exact (P i I).trans
      (H.actualS1_same_rough_physical_curve_aux_speed_rechart V (p i) D.p γ s C.continuousAt
        (src i s I) (D.source s (Ioo_subset_Icc_self S)) (J i I)).2.symm
  exact H.actualS1_same_rough_original_cut_window_has_physical_unit_phase_germ V D.p D.into
    D.B D.C D.CV D.spray D.auxC D.timeC VS q γ D.a D.b t D.mid D.rough
    (fun s S=>by rw [p₀ s S]; exact old s (p₁ s S)) G K KT
    ((show ∀ᶠ s in 𝓝 t,s∈Ioo D.a D.b from isOpen_Ioo.mem_nhds D.mid).mono fun s S=>⟨(p₀ s (Ioo_subset_Icc_self S)).symm,
      base s (p₁ s (Ioo_subset_Icc_self S))⟩) ρ F ψ ψL.continuous Fdiff L R ρq

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_one_global_original_clock_lifts_same_old_cut_rough_half_line
