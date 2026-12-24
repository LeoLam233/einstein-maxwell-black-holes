import TOD4_CORNER_ACTUAL_ANGLE_SIGNED_FLOW_PRIMITIVE_R2
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The degree-one identity for a genuine angular measure is
the integral of the original Killing derivative. This argument
keeps the signed rank-one factor, not its absolute value. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric ContinuousLinearMap
open scoped Topology
noncomputable section
variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

theorem actualOriginalAngle_one_physical_signed_test_integral_preserved
    (μ : Measure Y) [IsFiniteMeasure μ]
    (P : ℝ→Y→Y) (h f v : Y→ℝ)
    (pc : Continuous (fun z : ℝ×Y=>P z.1 z.2))
    (hc : Continuous h) (fc : Continuous f) (vc : Continuous v)
    (id : ∀ y,P 0 y=y) (group : ∀ s t y,P (s+t) y=P s (P t y))
    (inv : ∀ t,MeasurePreserving (P t) μ μ)
    (hd : ∀ y,HasDerivAt (fun t=>h (P t y)) (v y) 0)
    (ac : Continuous (actualOriginalAngleSignedPrimitive P h f)) :
    (∫ y,(1-v y)*f (P (-h y) y) ∂μ)=∫ y,f y ∂μ := by
  let A := actualOriginalAngleSignedPrimitive P h f
  let g := fun y=>f y-(1-v y)*f (P (-h y) y)
  let L := fun a : ℝ=>a • ContinuousLinearMap.id ℝ ℝ
  have q : Continuous (fun y=> (1-v y)*f (P (-h y) y)) :=
    (continuous_const.sub vc).mul (fc.comp (pc.comp (hc.neg.prodMk continuous_id)))
  have gc : Continuous g := fc.sub q
  have allCompact (a : Y→ℝ) : HasCompactSupport a := isClosed_closure.isCompact
  have fi : Integrable f μ := fc.integrable_of_hasCompactSupport (allCompact f)
  have qi : Integrable (fun y=>(1-v y)*f (P (-h y) y)) μ :=
    q.integrable_of_hasCompactSupport (allCompact _)
  have ai : Integrable A μ := ac.integrable_of_hasCompactSupport (allCompact A)
  obtain ⟨C,Cb⟩ := (isCompact_univ : IsCompact (univ : Set Y)).exists_bound_of_continuousOn gc.continuousOn
  have F (t : ℝ) : Continuous (fun y=>A (P t y)) :=
    ac.comp (pc.comp (continuous_const.prodMk continuous_id))
  have D (y : Y) (t : ℝ) : HasDerivAt (fun s=>A (P s y)) (g (P t y)) t := by
    have D₀ := actualOriginalAngleSignedPrimitive_true_flow_derivative P h f pc fc id group
      (P t y) (v (P t y)) (hd (P t y))
    have W : HasDerivAt (fun s : ℝ=>s-t) 1 t := (hasDerivAt_id t).sub_const t
    have wzero : (fun s : ℝ=>s-t) t=0 := sub_self t
    have E (s : ℝ) : A (P (s-t) (P t y))=A (P s y) := by rw [←group,sub_add_cancel]
    have J := D₀.hasFDerivAt.comp_hasDerivAt_of_eq t W wzero.symm
    have L : ((fun s=>A (P s (P t y))) ∘ fun s=>s-t)=(fun s=>A (P s y)) := funext E
    change HasDerivAt ((fun s=>A (P s (P t y))) ∘ fun s=>s-t)
      (ContinuousLinearMap.toSpanSingleton ℝ (g (P t y)) 1) t at J
    rw [L] at J
    simpa only [ContinuousLinearMap.toSpanSingleton_apply,one_smul] using J
  have Gm : AEStronglyMeasurable (fun y=>L (g (P (0:ℝ) y))) μ := by
    have C' : Continuous (fun y=>g (P (0:ℝ) y)) :=
      gc.comp (pc.comp (continuous_const.prodMk continuous_id))
    exact (C'.smul continuous_const).aestronglyMeasurable
  have N (y : Y) (t : ℝ) : ‖L (g (P t y))‖≤max C 0 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _)
    intro a
    have h : |g (P t y)|≤C := by
      simpa only [Real.norm_eq_abs] using Cb (P t y) (mem_univ _)
    change ‖g (P t y) • a‖≤_
    rw [norm_smul,Real.norm_eq_abs (g (P t y))]
    exact mul_le_mul_of_nonneg_right (h.trans (le_max_left _ _)) (norm_nonneg _)
  have fD (y : Y) (t : ℝ) : HasFDerivAt (fun s=>A (P s y)) (L (g (P t y))) t := by
    have Eq : (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (g (P t y)))=L (g (P t y)) := by
      apply ContinuousLinearMap.ext
      intro a
      change a*g (P t y)=g (P t y)*a
      exact mul_comm _ _
    exact Eq ▸ (D y t).hasFDerivAt
  have I := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Filter.univ_mem : (univ : Set ℝ)∈𝓝 0)
    (Eventually.of_forall (fun t=>(F t).aestronglyMeasurable))
    ((F 0).integrable_of_hasCompactSupport (allCompact _))
    Gm (Eventually.of_forall (fun y t _=>N y t)) (integrable_const (max C 0))
    (Eventually.of_forall (fun y t _=>fD y t))
  have e (t : ℝ) : (∫ y,A (P t y) ∂μ)=∫ y,A y ∂μ := by
    have m : AEStronglyMeasurable A (Measure.map (P t) μ) := by
      rw [(inv t).map_eq]
      exact ai.aestronglyMeasurable
    have E := integral_map (inv t).measurable.aemeasurable m
    rw [(inv t).map_eq] at E
    exact E.symm
  have W := I.unique (by simpa only [e] using (hasFDerivAt_const (𝕜:=ℝ) (∫ y,A y ∂μ) (0:ℝ)))
  let eval := ContinuousLinearMap.apply ℝ ℝ (1:ℝ)
  have eI : Integrable (fun y=>L (g (P (0:ℝ) y))) μ :=
    ((gc.comp (pc.comp (continuous_const.prodMk continuous_id))).smul continuous_const).integrable_of_hasCompactSupport
      (by exact isClosed_closure.isCompact)
  have w := congrArg eval W
  rw [←eval.integral_comp_comm eI] at w
  change (∫ y,L (g (P 0 y)) 1 ∂μ)=((0:ℝ→L[ℝ]ℝ) 1) at w
  have Z : (∫ y,g y ∂μ)=0 := by
    simpa only [L,id,_root_.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul,mul_one,
      _root_.zero_apply] using w
  unfold g at Z
  rw [integral_sub fi qi] at Z
  exact (sub_eq_zero.mp Z).symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalAngle_one_physical_signed_test_integral_preserved