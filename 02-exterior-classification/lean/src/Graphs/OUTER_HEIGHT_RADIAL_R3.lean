import TOD4_SCHAUDER_RADIAL_INTEGRALS_R2
import TOD4_GRAPH_H2_DIFFERENCE_QUOTIENT_ENERGY_R3
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Whole-space absolute kernel receipts for the C30R outer height
estimate. The original |·|⁻² is integrable on the unit core and
square-integrable on the whole complementary far tail. Both prices
are the genuine Euclidean Haar spherical density, not radius-dependent. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section

def graphRadialNear (r : ℝ) : ℝ := (Ioo (0:ℝ) 1).indicator (fun y=>(y^2)⁻¹) r
def graphRadialFarSq (r : ℝ) : ℝ := (Ioi (1:ℝ)).indicator (fun y=>y^(-4:ℝ)) r

def graphUnitAreaPrice : ℝ := 3*(volume : Measure SpaceModel).real (ball 0 1)

theorem graphRadialNear_weight :
    (fun r : ℝ=>r^2 • graphRadialNear r)=(Ioo (0:ℝ) 1).indicator (fun _=>1) := by
  funext r
  by_cases h : r∈Ioo (0:ℝ) 1
  · rw [graphRadialNear,indicator_of_mem h,indicator_of_mem h,smul_eq_mul,
      mul_inv_cancel₀ (pow_ne_zero 2 h.1.ne')]
  · simp only [graphRadialNear,indicator_of_notMem h,smul_zero]

theorem graphRadialFarSq_weight :
    (fun r : ℝ=>r^2 • graphRadialFarSq r)=(Ioi (1:ℝ)).indicator (fun r=>r^(-2:ℝ)) := by
  funext r
  by_cases h : r∈Ioi (1:ℝ)
  · rw [graphRadialFarSq,indicator_of_mem h,indicator_of_mem h,smul_eq_mul]
    have hr : 0<r := zero_lt_one.trans h
    rw [←Real.rpow_natCast,←Real.rpow_add hr]
    norm_num
  · simp only [graphRadialFarSq,indicator_of_notMem h,smul_zero]

theorem graphRadialNear_integrable_exact :
    Integrable (fun x : SpaceModel=>graphRadialNear ‖x‖) ∧
      (∫ x : SpaceModel,graphRadialNear ‖x‖)=graphUnitAreaPrice := by
  have hdim : Module.finrank ℝ SpaceModel=3 := finrank_euclideanSpace_fin
  let C := Ioo (0:ℝ) 1
  have hsub : C⊆Ioi 0 := Ioo_subset_Ioi_self
  have hMeas : MeasurableSet C := measurableSet_Ioo
  have hconst : IntegrableOn (fun _ : ℝ=>(1:ℝ)) C volume :=
    (continuous_const.intervalIntegrable (μ:=volume) (0:ℝ) 1).1.mono_set Ioo_subset_Ioc_self
  have hi : IntegrableOn (C.indicator (fun _=>(1:ℝ))) (Ioi 0) volume :=
    ((integrable_indicator_iff hMeas).mpr hconst).integrableOn
  constructor
  · rw [integrable_fun_norm_addHaar (volume : Measure SpaceModel),hdim]
    exact (show IntegrableOn (fun r : ℝ=>r^2 • graphRadialNear r) (Ioi 0) volume from
      graphRadialNear_weight.symm ▸ hi)
  · rw [integral_fun_norm_addHaar (volume : Measure SpaceModel),hdim]
    change (3 : ℕ) • (volume : Measure SpaceModel).real (ball 0 1) •
      (∫ r in Ioi (0:ℝ),r^2 • graphRadialNear r)=_
    rw [graphRadialNear_weight,setIntegral_indicator measurableSet_Ioo]
    have hI : Ioi (0:ℝ) ∩ Ioo 0 1=Ioo 0 1 := inter_eq_right.mpr hsub
    rw [hI,integral_const]
    simp only [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioo]
    norm_num [graphUnitAreaPrice,Measure.real,nsmul_eq_mul,smul_eq_mul]

theorem graphRadialFarSq_integrable_exact :
    Integrable (fun x : SpaceModel=>graphRadialFarSq ‖x‖) ∧
      (∫ x : SpaceModel,graphRadialFarSq ‖x‖)=graphUnitAreaPrice := by
  have hdim : Module.finrank ℝ SpaceModel=3 := finrank_euclideanSpace_fin
  let C := Ioi (1:ℝ)
  have hsub : C⊆Ioi 0 := Ioi_subset_Ioi zero_le_one
  have hMeas : MeasurableSet C := measurableSet_Ioi
  have hconst : IntegrableOn (fun r : ℝ=>r^(-2:ℝ)) C volume :=
    (integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by norm_num)
  have hi : IntegrableOn (C.indicator (fun r=>r^(-2:ℝ))) (Ioi 0) volume :=
    ((integrable_indicator_iff hMeas).mpr hconst).integrableOn
  constructor
  · rw [integrable_fun_norm_addHaar (volume : Measure SpaceModel),hdim]
    exact (show IntegrableOn (fun r : ℝ=>r^2 • graphRadialFarSq r) (Ioi 0) volume from
      graphRadialFarSq_weight.symm ▸ hi)
  · rw [integral_fun_norm_addHaar (volume : Measure SpaceModel),hdim]
    change (3 : ℕ) • (volume : Measure SpaceModel).real (ball 0 1) •
      (∫ r in Ioi (0:ℝ),r^2 • graphRadialFarSq r)=_
    rw [graphRadialFarSq_weight,setIntegral_indicator measurableSet_Ioi]
    have hI : Ioi (0:ℝ) ∩ Ioi 1=Ioi 1 := inter_eq_right.mpr hsub
    rw [hI,integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) zero_lt_one]
    norm_num [graphUnitAreaPrice,Measure.real,nsmul_eq_mul,smul_eq_mul]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphRadialNear_weight
#print axioms EMClassification.Tod4.graphRadialFarSq_weight
#print axioms EMClassification.Tod4.graphRadialNear_integrable_exact
#print axioms EMClassification.Tod4.graphRadialFarSq_integrable_exact