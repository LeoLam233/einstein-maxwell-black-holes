import TOD4_CORNER_ACTUAL_ANGLE_SIGNED_INTEGRAL_R4
import TOD4_CORNER_ACTUAL_LABEL_AREA_SAME_FLOW_PRESERVING
import NULL_AREA_MOVING_PRIMITIVE_R3
import Mathlib.Topology.UniformSpace.Compact

/-! Genuine angular signed density on a physical compact
label metric. The parameter primitive is continuous by a
uniform compact strip estimate, rather than an additional
condition on the actual height graph. Radius is unchanged. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric ContinuousLinearMap
open scoped Topology Interval
noncomputable section

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y]

theorem actualOriginalAngle_same_joint_compact_interval_integral_continuous
    (F : Y×ℝ→ℝ) (FC : Continuous F) :
    Continuous (fun y=>∫ t in (0:ℝ)..1,F (y,t)) := by
  let K := (univ : Set Y) ×ˢ Icc (0:ℝ) 1
  have Kc : IsCompact K := isCompact_univ.prod isCompact_Icc
  have uC := Kc.uniformContinuousOn_of_continuous FC.continuousOn
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.continuousAt_iff.mpr
  intro e e₀
  obtain ⟨d,d₀,D⟩ := (Metric.uniformContinuousOn_iff.mp uC) (e/2) (half_pos e₀)
  refine ⟨d,d₀,fun y Y=>?_⟩
  let a := fun t : ℝ=>F (y,t)
  let b := fun t : ℝ=>F (x,t)
  have aI : IntervalIntegrable a volume 0 1 :=
    (FC.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have bI : IntervalIntegrable b volume 0 1 :=
    (FC.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have ord : (0:ℝ)≤1 := zero_le_one
  have W (t : ℝ) (T : t∈uIoc (0:ℝ) 1) : ‖a t-b t‖≤e/2 := by
    have tK : t∈Icc (0:ℝ) 1 := by simpa only [uIcc_of_le ord] using uIoc_subset_uIcc T
    have B : dist (y,t) (x,t)<d := by
      simpa only [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg : 0≤dist y x)] using Y
    have R := D (y,t) (show (y,t)∈K from ⟨mem_univ _,tK⟩) (x,t) (show (x,t)∈K from ⟨mem_univ _,tK⟩) B
    simpa only [dist_eq_norm,a,b] using R.le
  change dist (∫ t in (0:ℝ)..1,a t) (∫ t in (0:ℝ)..1,b t)<e
  rw [dist_eq_norm,←intervalIntegral.integral_sub aI bI]
  have H : ‖∫ t in (0:ℝ)..1,a t-b t‖≤e/2 := by
    simpa only [sub_zero,abs_one,mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const W
  exact H.trans_lt (half_lt_self e₀)

theorem actualOriginalAngle_same_primitive_continuous
    (P : ℝ→Y→Y) (h f : Y→ℝ)
    (pc : Continuous (fun z : ℝ×Y=>P z.1 z.2)) (hc : Continuous h) (fc : Continuous f) :
    Continuous (actualOriginalAngleSignedPrimitive P h f) := by
  let F := fun z : Y×ℝ=>h z.1*f (P (-h z.1+h z.1*z.2) z.1)
  have CF : Continuous F := (hc.comp continuous_fst).mul
    (fc.comp (pc.comp ((((hc.comp continuous_fst).neg).add
      ((hc.comp continuous_fst).mul continuous_snd)).prodMk continuous_fst)))
  have E (y : Y) : actualOriginalAngleSignedPrimitive P h f y=∫ t in (0:ℝ)..1,F (y,t) := by
    unfold actualOriginalAngleSignedPrimitive
    change (∫ s in (-h y)..0,f (P s y))=∫ t in (0:ℝ)..1,h y*f (P (-h y+h y*t) y)
    rw [intervalIntegral.integral_const_mul]
    have R := intervalIntegral.smul_integral_comp_add_mul (a:=(0:ℝ)) (b:=1)
      (fun s=>f (P s y)) (h y) (-h y)
    simpa only [smul_eq_mul,mul_zero,add_zero,mul_one,neg_add_cancel] using R.symm
  rw [funext E]
  exact actualOriginalAngle_same_joint_compact_interval_integral_continuous F CF

theorem actualOriginalAngle_fixed_true_label_area_preserves_every_signed_integral
    [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y] [SecondCountableTopology Y]
    (A : ActualOriginalAngleMetricAtlas Y) (ν : Measure Y) [IsFiniteMeasure ν]
    (read : ∀ p,ν.restrict (A.chart p).source=(A.localMeasure p).restrict (A.chart p).source)
    (P : ℝ→Y≃ₜY) (h f v : Y→ℝ)
    (pc : Continuous (fun z : ℝ×Y=>P z.1 z.2))
    (hc : Continuous h) (fc : Continuous f) (vc : Continuous v)
    (id : ∀ y,P 0 y=y) (group : ∀ s t y,P (s+t) y=P s (P t y))
    (geo : ∀ t,A.Isometry (P t))
    (hd : ∀ y,HasDerivAt (fun t=>h (P t y)) (v y) 0) :
    (∫ y,(1-v y)*f (P (-h y) y) ∂ν)=∫ y,f y ∂ν :=
  actualOriginalAngle_one_physical_signed_test_integral_preserved ν
    (fun t y=>P t y) h f v pc hc fc vc id group
    (fun t=>A.same_actual_label_area_measurePreserving ν read (P t) (geo t)) hd
    (actualOriginalAngle_same_primitive_continuous (fun t y=>P t y) h f pc hc fc)

theorem actualOriginalAngle_actual_label_metric_has_its_own_signed_preservation
    [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y] [SecondCountableTopology Y]
    (A : ActualOriginalAngleMetricAtlas Y) (P : ℝ→Y≃ₜY) (h f v : Y→ℝ)
    (pc : Continuous (fun z : ℝ×Y=>P z.1 z.2))
    (hc : Continuous h) (fc : Continuous f) (vc : Continuous v)
    (id : ∀ y,P 0 y=y) (group : ∀ s t y,P (s+t) y=P s (P t y))
    (geo : ∀ t,A.Isometry (P t))
    (hd : ∀ y,HasDerivAt (fun t=>h (P t y)) (v y) 0) :
    ∃ ν : Measure Y,IsFiniteMeasure ν ∧
      (∀ p,ν.restrict (A.chart p).source=(A.localMeasure p).restrict (A.chart p).source) ∧
      (∀ t,MeasurePreserving (P t) ν ν) ∧
      (∫ y,(1-v y)*f (P (-h y) y) ∂ν)=∫ y,f y ∂ν := by
  obtain ⟨ν,N,read⟩ := A.same_actual_label_area_exists
  let _ : IsFiniteMeasure ν := N
  have MP (t : ℝ) : MeasurePreserving (P t) ν ν :=
    A.same_actual_label_area_measurePreserving ν read (P t) (geo t)
  exact ⟨ν,N,read,MP,actualOriginalAngle_one_physical_signed_test_integral_preserved ν
    (fun t y=>P t y) h f v pc hc fc vc id group MP hd
    (actualOriginalAngle_same_primitive_continuous (fun t y=>P t y) h f pc hc fc)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalAngle_same_primitive_continuous
#print axioms EMClassification.Tod4.actualOriginalAngle_fixed_true_label_area_preserves_every_signed_integral
#print axioms EMClassification.Tod4.actualOriginalAngle_actual_label_metric_has_its_own_signed_preservation
