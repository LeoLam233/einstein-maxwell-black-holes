import TOD2_CORNER_GNC_ACTUAL_COMPLETED_METRIC_A_RAYS_ON_AXIS_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_EXP_COMMON_LAUNCH_R2

/-! Read both axes of the exact Exp transition in the very same old
completed metric. On the transverse axis the original exterior
B-ray is affine with constant velocity, not a formal Taylor ray. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem actual_short_exponential_reads_any_same_physical_unit_arc
    {G:Cov2} {O:Set SpaceTimeModel} {p:SpaceTimeModel}
    (A:ActualChartIVP G O p) (reg:RegularSpray G O)
    (q:GeodesicState) (Q:q∈A.domain) (c:ℝ→GeodesicState)
    (C:TrueGeodesicArc G O c (Icc (0:ℝ) 1)) (c0:c 0=q) :
    A.exp q=(c 1).1 := by
  have U : TrueGeodesicArc G O (A.unitArc q) (Icc (0:ℝ) 1) :=
    fun t ht=>A.unitArc_true Q t ⟨(by norm_num : (-1:ℝ)≤0).trans ht.1,ht.2⟩
  have h : A.unitArc q 0=c 0 := (A.unitArc_zero q).trans c0.symm
  have e := trueGeodesicArc_unique reg U C h (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  exact (A.unitArc_one Q).symm.trans (congrArg Prod.fst e)

theorem actual_short_exponential_reads_same_base_at_rest
    {G:Cov2} {O:Set SpaceTimeModel} {p:SpaceTimeModel}
    (A:ActualChartIVP G O p) (reg:RegularSpray G O)
    (z:SpaceTimeModel) (Z:z∈O) (Q:(z,0)∈A.domain) :
    A.exp (z,0)=z := by
  let c:=fun _:ℝ=>(z,(0:SpaceTimeModel))
  have C : TrueGeodesicArc G O c (Icc (0:ℝ) 1) := by
    intro t _
    refine ⟨Z,?_⟩
    have E : geodesicField G (c t)=(0:GeodesicState) := by
      apply Prod.ext
      · rfl
      · rw [chartGamma_geodesic]
        change -chartGamma G z 0 0=0
        simp
    rw [E]
    exact hasDerivAt_const t (z,(0:SpaceTimeModel))
  exact actual_short_exponential_reads_any_same_physical_unit_arc A reg (z,0) Q c C rfl

theorem gnc_actual_same_completed_exp_reads_transverse_axis
    (κ P:ℝ) (f:SpaceTimeModel→ℝ) (h:Fin 2→SpaceTimeModel→ℝ)
    (γ:Fin 2→Fin 2→SpaceTimeModel→ℝ) {O:Set SpaceTimeModel} {p:SpaceTimeModel}
    (A:ActualChartIVP (gncActualCompletedMetricMatrix κ P f h γ) O p)
    (reg:RegularSpray (gncActualCompletedMetricMatrix κ P f h γ) O) (z:SpaceTimeModel) (B:ℝ)
    (Q:(z,B • eAxis 1)∈A.domain)
    (room:∀t∈Icc (0:ℝ) 1,z+t • (B • eAxis 1)∈O) :
    A.exp (z,B • eAxis 1)=z+B • eAxis 1 := by
  let c:=fun t:ℝ=>(z+t • (B • eAxis 1),B • eAxis 1)
  have C : TrueGeodesicArc (gncActualCompletedMetricMatrix κ P f h γ) O c (Icc (0:ℝ) 1) :=
    (gnc_actual_corner_metric_B_ray_same_true_spray κ P f h γ z B O room).1
  have E0 : c 0=(z,B • eAxis 1) := by simp [c]
  have E1 := actual_short_exponential_reads_any_same_physical_unit_arc A reg _ Q c C E0
  simpa only [c,one_smul] using E1

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.actual_short_exponential_reads_any_same_physical_unit_arc
#print axioms EMClassification.WedgeEdge.actual_short_exponential_reads_same_base_at_rest
#print axioms EMClassification.WedgeEdge.gnc_actual_same_completed_exp_reads_transverse_axis
