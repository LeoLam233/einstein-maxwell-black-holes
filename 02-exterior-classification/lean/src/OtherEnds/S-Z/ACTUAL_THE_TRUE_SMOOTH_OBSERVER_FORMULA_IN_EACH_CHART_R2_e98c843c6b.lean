import TOD6_HORIZON_ACTUAL_NORMALIZED_NULL_PHASE_ALL_CHARTS
import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_COVECTOR_WRITTEN_READ_R3
import TOD6_HORIZON_GENERATOR_FRAME_COVECTOR_CONSTRAINT_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_OPERATOR_CONTINUOUS
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- κ of the reparametrized curve involves a derivative of the
original observer speed. It really exists globally and is continuous:
each native chart reads the derivative of the *same scalar* and can
therefore be used locally to prove continuity. -/
theorem ClassificationInput.other_end_actual_original_null_flow_and_smooth_physical_covector_pay_the_reciprocal_clock_and_its_continuous_first_derivative
    (H:ClassificationInput (M:=M) (S:=S)) (O:(q:M)→TVec q)
    (c:ℝ→M×SpaceTimeModel) (hN:∀ t:ℝ,H.OriginalNormalizedNullAt O c t)
    (lam:(q:M)→TVec q→L[ℝ]ℝ)
    (hLam:∀ j:M,∀ z∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (horizonFrameWrittenCovector lam j) z)
    (hLeg:∀ t:ℝ,lam (c t).1 (c t).2≠0) (rawRate:ℝ→ℝ) (hrawRate:Continuous rawRate)
    (hJet:∀ t:ℝ,∀ j:M,(c t).1∈(extChartAt STModel j).source →
      let x:=fun s:ℝ => (phaseIn j (c s)).1
      let v:=fun s:ℝ => (phaseIn j (c s)).2
      HasDerivAt x (v t) t ∧ HasDerivAt v (rawRate t • v t-chartGamma (coordTensor H.g j) (x t) (v t) (v t)) t) :
    let a:=fun t:ℝ => (lam (c t).1 (c t).2)⁻¹
    Continuous a ∧ Continuous (deriv a) ∧ ∀ t:ℝ,HasDerivAt a (deriv a t) t := by
  let a:=fun t:ℝ => (lam (c t).1 (c t).2)⁻¹
  let B:=fun j:M => horizonFrameWrittenCovector lam j
  let J:=fun (j:M) (z:GeodesicState) (r:ℝ) =>
    -(fderiv ℝ (B j) z.1 z.2 z.2+B j z.1 (r • z.2-chartGamma (coordTensor H.g j) z.1 z.2 z.2))/(B j z.1 z.2)^2
  have hR (t:ℝ) (j:M) (hj:(c t).1∈(extChartAt STModel j).source) :
      B j (phaseIn j (c t)).1 (phaseIn j (c t)).2=lam (c t).1 (c t).2 :=
    horizon_frame_written_covector_physical_read lam j (c t).1 hj (c t).2
  have hD (t:ℝ) (j:M) (hj:(c t).1∈(extChartAt STModel j).source) :
      HasDerivAt a (J j (phaseIn j (c t)) (rawRate t)) t := by
    let x:=fun s:ℝ => (phaseIn j (c s)).1
    let v:=fun s:ℝ => (phaseIn j (c s)).2
    obtain ⟨hx,hv⟩:=hJet t j hj
    have hl : DifferentiableAt ℝ (B j) (x t) := (hLam j _ ((extChartAt STModel j).map_source hj)).differentiableAt (by norm_num)
    have hPair:=(hl.hasFDerivAt.comp_hasDerivAt t hx).clm_apply hv
    have hn : B j (x t) (v t)≠0 := (hR t j hj).trans_ne (hLeg t)
    have hInv:=hPair.inv hn
    apply hInv.congr_of_eventuallyEq
    filter_upwards [(hN t).1.preimage_mem_nhds ((isOpen_extChartAt_source j).mem_nhds hj)] with u hu
    exact congrArg Inv.inv (hR u j hu).symm
  have hA (t:ℝ) : HasDerivAt a (deriv a t) t := (hD t (c t).1 (mem_extChartAt_source _)).differentiableAt.hasDerivAt
  refine ⟨continuous_iff_continuousAt.mpr (fun t => (hA t).continuousAt),?_,hA⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  let j:=(c t).1
  let x:=fun s:ℝ => (phaseIn j (c s)).1
  let v:=fun s:ℝ => (phaseIn j (c s)).2
  let G:=coordTensor H.g j
  have hj : (c t).1∈(extChartAt STModel j).source := mem_extChartAt_source j
  have ht : x t∈(extChartAt STModel j).target := (extChartAt STModel j).map_source hj
  have hp:=hJet t j hj
  have hx : ContinuousAt x t := hp.1.continuousAt
  have hv : ContinuousAt v t := hp.2.continuousAt
  have hl : ContDiffAt ℝ ∞ (B j) (x t) := hLam j _ ht
  have hLc:=(hl.continuousAt.comp (f:=x) hx)
  have hDL:=((hl.of_le (by norm_num : (1+1:WithTop ENat)≤∞)).fderiv_right_succ.continuousAt.comp (f:=x) hx)
  have hΓ : ContinuousAt (chartGamma G) (x t) := (actualChartGamma_smooth H.g H.g_smooth H.lorentz j).continuousOn.continuousAt
    ((isOpen_extChartAt_target j).mem_nhds ht)
  have hC:=((hΓ.comp (f:=x) hx).clm_apply hv).clm_apply hv
  have hP:=(hDL.clm_apply hv).clm_apply hv
  have hQ:=hLc.clm_apply ((hrawRate.continuousAt.smul hv).sub hC)
  have hL:=hLc.clm_apply hv
  have hn : B j (x t) (v t)≠0 := (hR t j hj).trans_ne (hLeg t)
  have hVal : ContinuousAt (fun s:ℝ => J j (phaseIn j (c s)) (rawRate s)) t :=
    (hP.add hQ).neg.div (hL.pow 2) (pow_ne_zero 2 hn)
  apply hVal.congr_of_eventuallyEq
  filter_upwards [(hN t).1.preimage_mem_nhds ((isOpen_extChartAt_source j).mem_nhds hj)] with u hu
  exact (hD u j hu).deriv

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_null_flow_and_smooth_physical_covector_pay_the_reciprocal_clock_and_its_continuous_first_derivative
