import TOD4_S1_ACTUAL_ORIGINAL_NATIVE_COVER_FOR_ONE_AUXILIARY_SMOOTHER_R3
import TOD4_S1_ACTUAL_LSC_VALUE_PHYSICAL_ZERO_EXTENSION_IN_NATIVE_SMOOTHER_R2

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {V : (x : M)→TVec x} {O : Set M} {p : M}

def ActualS1AuxiliaryBorelRoom.average (R : ActualS1AuxiliaryBorelRoom H V O p)
    (ψ : ℝ→ℝ) (h : M→ℝ) (x : SpaceTimeModel) : ℝ :=
  ∫ v,actualS1MetricRadialDensity (H.actualS1AuxiliaryWrittenMetric V p) ψ (x,v)*
    h ((extChartAt STModel p).symm (R.A.exp (x,v)))

def ActualS1AuxiliaryBorelRoom.mass (_R : ActualS1AuxiliaryBorelRoom H V O p)
    (ψ : ℝ→ℝ) (x : SpaceTimeModel) : ℝ :=
  ∫ v,actualS1MetricRadialDensity (H.actualS1AuxiliaryWrittenMetric V p) ψ (x,v)

theorem ActualS1AuxiliaryBorelRoom.exp_of_true_domain_in_original_tube
    (R : ActualS1AuxiliaryBorelRoom H V O p) {z : GeodesicState} (Z : z∈R.A.domain) :
    R.A.exp z∈actualS1AuxiliaryNativeTube p O := by
  have E := (R.A.unitArc_true Z 1 (right_mem_Icc.mpr (by norm_num : (-1:ℝ)≤1))).1
  rwa [R.A.unitArc_one Z] at E

/-- Same true mean, after division by its own positive mass. The
test may be merely LSC in spacetime. It is not replaced outside
its native domain at any nonzero tangent-weight sample. -/
theorem ActualS1AuxiliaryBorelRoom.normalized_average_of_same_physical_lsc_value_is_smooth
    (R : ActualS1AuxiliaryBorelRoom H V O p) (ψ : ℝ→ℝ)
    (DS : ContDiffOn ℝ ∞ (actualS1MetricRadialDensity (H.actualS1AuxiliaryWrittenMetric V p) ψ)
      ((actualS1AuxiliaryNativeTube p O)×ˢuniv))
    (sup : ∀ x∈R.K,∀ v : SpaceTimeModel,R.δ<‖v‖→
      actualS1MetricRadialDensity (H.actualS1AuxiliaryWrittenMetric V p) ψ (x,v)=0)
    (mass : ∀ x∈R.K,0<R.mass ψ x)
    (h : M→ℝ) (hs : LowerSemicontinuous h) (B : ℝ) (B0 : 0≤B)
    (hB : ∀ x,0≤h x ∧ h x≤B) :
    ContDiffOn ℝ ∞ (fun x=>R.average ψ h x/R.mass ψ x) R.U := by
  let e := extChartAt STModel p
  let ρ := actualS1MetricRadialDensity (H.actualS1AuxiliaryWrittenMetric V p) ψ
  obtain ⟨f,fm,fb,fe⟩ := actualS1_original_lsc_nonnegative_scalar_has_bounded_native_Borel_test p h hs B B0 hB
  have A := R.smoother ρ DS sup f fm B (fun y=>(fb y).1) (fun y=>(fb y).2)
  have E (x : SpaceTimeModel) (X : x∈R.U) : R.average ψ h x=(∫ v,ρ (x,v)*f (R.A.exp (x,v))) := by
    apply integral_congr_ae
    filter_upwards with v
    by_cases Z : ρ (x,v)=0
    · change ρ (x,v)*h (e.symm (R.A.exp (x,v)))=ρ (x,v)*f (R.A.exp (x,v))
      rw [Z,zero_mul,zero_mul]
    · have D := R.domain _ (R.UK X) v (le_of_not_gt (fun vv=>Z (sup _ (R.UK X) v vv)))
      have T := (R.exp_of_true_domain_in_original_tube D).1
      change ρ (x,v)*h (e.symm (R.A.exp (x,v)))=ρ (x,v)*f (R.A.exp (x,v))
      rw [fe _ T]
  have As : ContDiffOn ℝ ∞ (R.average ψ h) R.U := A.congr E
  have z := R.smoother ρ DS sup (fun _=>1) measurable_const 1 (fun _=>zero_le_one) (fun _=>le_rfl)
  have Ms : ContDiffOn ℝ ∞ (R.mass ψ) R.U := by
    change ContDiffOn ℝ ∞ (fun x=>∫ v,ρ (x,v)) R.U
    exact z.congr (fun x _=>by simp only [mul_one])
  exact As.div Ms (fun x X=>(mass _ (R.UK X)).ne')

end
end EMClassification
#print axioms EMClassification.ActualS1AuxiliaryBorelRoom.exp_of_true_domain_in_original_tube
#print axioms EMClassification.ActualS1AuxiliaryBorelRoom.normalized_average_of_same_physical_lsc_value_is_smooth
