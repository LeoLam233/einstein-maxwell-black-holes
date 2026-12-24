import TOD4_S1_ACTUAL_SAME_ROUGH_CUT_AFFINE_AUXILIARY_ROOM_PRODUCTION_R5
import TOD4_S1_ACTUAL_SAME_GLOBAL_AUXILIARY_CLOCK_PHYSICAL_GERM_R5

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold RealInnerProductSpace Interval ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A genuine original rough cut chart window gives a normalized
physical null phase germ on the same compact curve after a single
global auxiliary arclength change of time. This produces, rather
than assumes, the nullness, future sign, original physical geodesic
jet and fixed unit scale of the lifted path. -/
theorem ClassificationInput.actualS1_same_rough_original_cut_window_has_physical_unit_phase_germ
    (H : ClassificationInput (M:=M) (S:=S)) (V : (p : M)→TVec p) (p : M)
    {O : Set SpaceTimeModel} (ho : O⊆(extChartAt STModel p).target)
    {z : SpaceTimeModel} {A : ActualChartIVP (coordTensor H.g p) O z}
    (B : ActualNormalBox A) (C : ChartCone (coordTensor H.g p) O (writtenTime H.timeDirection p))
    (CV : ChartCone (coordTensor H.g p) O (writtenTime V p))
    (hG : RegularSpray (coordTensor H.g p) O)
    (auxC : ContinuousOn (H.originalAuxiliaryNullMetric V p) O)
    (timeC : ContinuousOn (writtenTime H.timeDirection p) O)
    (smoothObserver : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (q : ℝ→SpaceTimeModel) (γ : ℝ→M) (a b t : ℝ) (T : t∈Ioo a b)
    (Q : ChartLipschitzCausalTrace (coordTensor H.g p) (writtenTime H.timeDirection p) z B.r q a b)
    (cut : ∀ s∈Icc a b,(extChartAt STModel p).symm (q s)∈closure (range H.cut.inclusion))
    (distinct : ∀ s∈Ioo a b,q a≠q s) (K : Set M)
    (timelikeK : ∀ y∈K,H.g y (V y) (V y)<0)
    (base : ∀ᶠ s in 𝓝 t,γ s=(extChartAt STModel p).symm (q s) ∧ γ s∈K)
    (ρ F ψ : ℝ→ℝ) (ψC : Continuous ψ)
    (Fdiff : ∀ a b,a≤b→F b-F a=∫ s in a..b,ρ s)
    (left : ∀ s,ψ (F s)=s) (right : ∀ s,F (ψ s)=s)
    (realρ : ∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo a b→
      ρ s=Real.sqrt (H.originalAuxiliaryNullMetric V p (q s) (deriv q s) (deriv q s))) :
    ∃ c : ℝ→M×SpaceTimeModel,
      (∀ᶠ s in 𝓝 (F t),H.OriginalNormalizedNullAt V c s ∧
        (⟨c s⟩ : OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase V K) ∧
      (Prod.fst∘c)=ᶠ[𝓝 (F t)](γ∘ψ) := by
  let v := B.log (q a) (q t)
  let L := InnerProductSpace.toDual ℝ SpaceTimeModel v
  let τ := fun s=>L (B.log (q a) (q s))/L v/2
  let J := A.unitArc (q a,(2:ℝ) • v)
  obtain ⟨α,β,m,l,h,m0,Tl,Tτ,room,τmaps,⟨N,NL⟩,read,pace,arc,DC,fields⟩ :=
    H.actualS1_same_old_cut_true_affine_auxiliary_room V p ho B C CV hG auxC timeC q a b t T Q cut distinct
  have R : ∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo l h→
      ρ s=Real.sqrt (H.originalAuxiliaryNullMetric V p (q s) (deriv q s) (deriv q s)) := by
    have il : Ioo l h⊆Ioo a b := by
      have p₁ : a≤l := (room (left_mem_Icc.mpr (Tl.1.le.trans Tl.2.le))).1
      have p₂ : h≤b := (room (right_mem_Icc.mpr (Tl.1.le.trans Tl.2.le))).2
      exact Ioo_subset_Ioo p₁ p₂
    filter_upwards [realρ] with s S T
    exact S (il T)
  exact H.actualS1_same_global_auxiliary_clock_has_original_normalized_physical_phase_germ
    V p q (Prod.fst∘J) (Prod.snd∘J) γ τ ρ F ψ l h t α β m Tl (Tτ.1.le.trans Tτ.2.le) m0 N
    (NL.mono Ioo_subset_Icc_self) (fun _ s=>τmaps (Ioo_subset_Icc_self s))
    (read.mono Ioo_subset_Icc_self) (base.mono fun _ s=>s.1)
    K (base.mono fun _ s=>s.2) (fun r R=>ho (arc r R).1) smoothObserver timelikeK
    (fun r R=>(arc r R).2.fst) (fun r R=>by
      have K := (ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel).hasFDerivAt.comp_hasDerivAt r (arc r R).2
      change HasDerivAt (Prod.snd∘J) (geodesicField (coordTensor H.g p) (J r)).2 r at K
      change HasDerivAt (Prod.snd∘J) (-chartGamma (coordTensor H.g p) (J r).1 (J r).2 (J r).2) r
      rwa [show (geodesicField (coordTensor H.g p) (J r)).2=
        -chartGamma (coordTensor H.g p) (J r).1 (J r).2 (J r).2 from
          chartGamma_geodesic (coordTensor H.g p) (J r).1 (J r).2] at K)
    (fun r R=>(fields r R).2.1) (fun r R=>(fields r R).2.2.le)
    DC (fun r R=>(fields r R).1) pace R Fdiff ψC left right

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_rough_original_cut_window_has_physical_unit_phase_germ
