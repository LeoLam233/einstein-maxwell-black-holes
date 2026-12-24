import TOD6_HORIZON_ACTUAL_GRAPHCOS_JOINT_C1_R2
import TOD6_HORIZON_GRAPH_PARAM_INTEGRAL_AEMEASURABLE_R3

open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

theorem horizon_vertical_jet_read (f : ℝ×SpaceModel → ℝ) (p : ℝ×SpaceModel)
    (hf : DifferentiableAt ℝ f p) :
    deriv (fun t => f (t,p.2)) p.1 = fderiv ℝ f p (1,0) := by
  have hL : HasDerivAt (fun t : ℝ => (t,p.2)) ((1,0) : ℝ×SpaceModel) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt p.1 hL).deriv

theorem horizon_vertical_jet_continuousOn
    (f : ℝ×SpaceModel → ℝ) {O : Set (ℝ×SpaceModel)}
    (h : ∀ p ∈ O, ContDiffAt ℝ 1 f p) :
    ContinuousOn (fun p : ℝ×SpaceModel => deriv (fun t => f (t,p.2)) p.1) O := by
  have hEq : EqOn (fun p : ℝ×SpaceModel => fderiv ℝ f p (1,0))
      (fun p : ℝ×SpaceModel => deriv (fun t => f (t,p.2)) p.1) O := by
    intro p hp
    exact (horizon_vertical_jet_read f p ((h p hp).differentiableAt (by decide))).symm
  apply ContinuousOn.congr _ (fun p hp => (hEq hp).symm)
  intro p hp
  have h₀ : ContDiffAt ℝ (0+1) f p := h p hp
  exact (h₀.fderiv_right_succ.clm_apply contDiffAt_const).continuousAt.continuousWithinAt

theorem horizon_physical_graph_drift_aemeasurable
    (G : Cov2) (b w : SpaceModel → ℝ) {K : Set SpaceModel} (hK : IsCompact K)
    {T : ℝ} (hBox : ∀ x ∈ K, b x ∈ Icc (-T) T ∧ w x ∈ Icc (-T) T)
    (hb : ContinuousOn b K) (hw : ContinuousOn w K)
    (hdw : ∀ j : Fin 3, ContinuousOn (fun x => fderiv ℝ w x (nullAreaWrittenAxis j)) K)
    (hJet : ∀ p ∈ Icc (-T) T ×ˢ K,
      (∀ i j, ContDiffAt ℝ 1 (fun y : ℝ×SpaceModel => horizonPhysicalGraphA G y.2 i y.1 j) p) ∧
      ∀ i, ContDiffAt ℝ 1 (fun y : ℝ×SpaceModel => horizonPhysicalGraphC G y.2 i y.1) p)
    (i : Fin 3) :
    AEStronglyMeasurable (fun x => ∫ θ in (0:ℝ)..1,
      (∑ j, deriv (fun u => horizonPhysicalGraphA G x i u j)
        (b x+θ*(w x-b x))*fderiv ℝ w x (nullAreaWrittenAxis j))+
      deriv (horizonPhysicalGraphC G x i) (b x+θ*(w x-b x))) ((volume : Measure SpaceModel).restrict K) := by
  refine horizon_graph_parametric_integral_aemeasurable_on_compact hK.measurableSet
    (fun y : SpaceModel × ℝ =>
      (∑ j : Fin 3, deriv (fun u => horizonPhysicalGraphA G y.1 i u j)
        (b y.1+y.2*(w y.1-b y.1))*fderiv ℝ w y.1 (nullAreaWrittenAxis j))+
      deriv (horizonPhysicalGraphC G y.1 i) (b y.1+y.2*(w y.1-b y.1))) ?_
  let H := fun y : SpaceModel × ℝ => (b y.1+y.2*(w y.1-b y.1),y.1)
  let θSet := K ×ˢ Icc (0:ℝ) 1
  let toSet := Icc (-T) T ×ˢ K
  have hBK : ContinuousOn (b ∘ Prod.fst) θSet :=
    hb.comp continuous_fst.continuousOn (fun _ h => h.1)
  have hWK : ContinuousOn (w ∘ Prod.fst) θSet :=
    hw.comp continuous_fst.continuousOn (fun _ h => h.1)
  have hH : ContinuousOn H θSet :=
    (hBK.add (continuous_snd.continuousOn.mul (hWK.sub hBK))).prodMk continuous_fst.continuousOn
  have hMap : MapsTo H θSet toSet := by
    intro y hy
    obtain ⟨hbv,hwv⟩ := hBox y.1 hy.1
    have hθ : y.2 ∈ Icc (0:ℝ) 1 := hy.2
    refine ⟨⟨?_,?_⟩,hy.1⟩
    · change -T ≤ b y.1+y.2*(w y.1-b y.1)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hbv.1) (sub_nonneg.mpr hθ.2),
        mul_nonneg (sub_nonneg.mpr hwv.1) hθ.1]
    · change b y.1+y.2*(w y.1-b y.1) ≤ T
      nlinarith only [mul_nonneg (sub_nonneg.mpr hbv.2) (sub_nonneg.mpr hθ.2),
        mul_nonneg (sub_nonneg.mpr hwv.2) hθ.1]
  have hA (j : Fin 3) : ContinuousOn (fun y : SpaceModel × ℝ =>
      deriv (fun t => horizonPhysicalGraphA G y.1 i t j) (H y).1) θSet := by
    change ContinuousOn ((fun p : ℝ×SpaceModel =>
      deriv (fun t => horizonPhysicalGraphA G p.2 i t j) p.1) ∘ H) θSet
    exact (horizon_vertical_jet_continuousOn _ (fun p hp => (hJet p hp).1 i j)).comp hH hMap
  have hC : ContinuousOn (fun y : SpaceModel × ℝ =>
      deriv (horizonPhysicalGraphC G y.1 i) (H y).1) θSet := by
    change ContinuousOn ((fun p : ℝ×SpaceModel => deriv (horizonPhysicalGraphC G p.2 i) p.1) ∘ H) θSet
    exact (horizon_vertical_jet_continuousOn _ (fun p hp => (hJet p hp).2 i)).comp hH hMap
  have hProd (j : Fin 3) : ContinuousOn (fun y : SpaceModel × ℝ =>
      deriv (fun u => horizonPhysicalGraphA G y.1 i u j) (H y).1*
        fderiv ℝ w y.1 (nullAreaWrittenAxis j)) θSet :=
    (hA j).mul ((hdw j).comp continuous_fst.continuousOn (fun _ hy => hy.1))
  apply (((hProd 0).add (hProd 1)).add (hProd 2)).add hC |>.congr
  intro y _
  simp only [Fin.sum_univ_three,Pi.add_apply,H]

end
end EMClassification
#print axioms EMClassification.horizon_vertical_jet_read
#print axioms EMClassification.horizon_vertical_jet_continuousOn
#print axioms EMClassification.horizon_physical_graph_drift_aemeasurable