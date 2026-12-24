import TOD6_HORIZON_GENERATOR_ACTUAL_RADIAL_FOLIATION_AFFINE_NULL_GERM
import TOD6_HORIZON_GENERATOR_TUBE_NULL_CROSS_EXACT_R2
import TOD2_CORNER_GNC_ACTUAL_METRIC_TIME_SHEET_ORDER

/-! The true physical transverse null-geodesic foliation gives
the entire Gaussian radial row. The center is the same radial
projection to its original sheet and both signs of the affine
parameter are handled without another chart. -/
namespace EMClassification.WedgeEdge
open Set Filter
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

def gncActualRadialFoot (x:SpaceTimeModel) : SpaceTimeModel :=
  x-axisRead 1 x • eAxis 1

theorem gnc_actual_radial_foot_same_sheet (x:SpaceTimeModel) :
    axisRead 1 (gncActualRadialFoot x)=0 ∧
    gncActualRadialFoot x+axisRead 1 x • eAxis 1=x := by
  have V : axisRead 1 (eAxis 1)=1 := by simp [axisRead,eAxis]
  refine ⟨?_,?_⟩
  · unfold gncActualRadialFoot
    rw [map_sub,map_smul,V,smul_eq_mul,mul_one,sub_self]
  · unfold gncActualRadialFoot
    exact sub_add_cancel _ _

set_option maxHeartbeats 900000 in
theorem gnc_original_actual_radial_null_arcs_produce_complete_radial_row
    (G:Cov2) (ψ:SpaceTimeModel→SpaceTimeModel)
    (D:Set SpaceTimeModel) (d:IsOpen D) (O:Set SpaceTimeModel)
    (H:ContDiffOn ℝ 2 ψ D)
    (Sweep:∀x∈D,∀t∈Icc (min 0 (axisRead 1 x)) (max 0 (axisRead 1 x)),
      gncActualRadialFoot x+t • eAxis 1∈D)
    (Jet:∀x∈D,MetricJetAt G (ψ x) ∧ (G (ψ x)).det≠0 ∧
      ∀u v,chartB G (ψ x) u v=chartB G (ψ x) v u)
    (Radial:∀x∈D,∃U:Set ℝ,IsOpen U ∧ 0∈U ∧
      ∃q:ℝ→GeodesicState,TrueGeodesicArc G O q U ∧
        MapsTo (fun t:ℝ=>x+t • eAxis 1) U D ∧
        EqOn (fun t=>ψ (x+t • eAxis 1)) (fun t=>(q t).1) U ∧
        chartB G (q 0).1 (q 0).2 (q 0).2=0)
    (Centre:∀x∈D,axisRead 1 x=0→∀i:Ix4,i≠1→
      immersionMetric G ψ x (eAxis i) (eAxis 1)=(if i=0 then 1 else 0)) :
    ∀x∈D,∀i:Ix4,immersionMetric G ψ x (eAxis i) (eAxis 1)=(if i=0 then 1 else 0) := by
  have As := horizon_tube_radial_foliation_pays_affine_and_null_germ G ψ (eAxis 1) D d O H Radial
  intro x hx i
  by_cases I:i=1
  · subst i
    simpa only [Fin.reduceEq,ite_false,Pi.zero_apply] using (As.2 x hx).self_of_nhds
  · let r:=axisRead 1 x
    let z:=gncActualRadialFoot x
    have zs : axisRead 1 z=0 := (gnc_actual_radial_foot_same_sheet x).1
    have zx : z+r • eAxis 1=x := (gnc_actual_radial_foot_same_sheet x).2
    have zr : z∈D := by
      have S : (0:ℝ)∈Icc (min 0 r) (max 0 r) := ⟨min_le_left _ _,le_max_left _ _⟩
      simpa only [z,zero_smul,add_zero] using Sweep x hx 0 S
    have R : immersionMetric G ψ x (eAxis i) (eAxis 1)=immersionMetric G ψ z (eAxis i) (eAxis 1) := by
      by_cases r0:0≤r
      · have A (t:ℝ) (ht:t∈Icc 0 r) : z+t • eAxis 1∈D :=
          Sweep x hx t (by change t∈Icc (min 0 r) (max 0 r);rwa [min_eq_left r0,max_eq_right r0])
        have C := horizon_generator_tube_null_cross_exact G ψ z (eAxis i) (eAxis 1) r0
          (fun t ht=>Jet _ (A t ht)) (fun t ht=>(H _ (A t ht)).contDiffAt (d.mem_nhds (A t ht)))
          (fun t ht=>As.1 _ (A t ht)) (fun t ht=>As.2 _ (A t ht))
        simpa only [zx,zero_smul,add_zero] using C
      · have R0 : r≤0 := le_of_not_ge r0
        have A (t:ℝ) (ht:t∈Icc r 0) : z+t • eAxis 1∈D :=
          Sweep x hx t (by change t∈Icc (min 0 r) (max 0 r);rwa [min_eq_right R0,max_eq_left R0])
        have C := horizon_generator_tube_null_cross_exact G ψ z (eAxis i) (eAxis 1) R0
          (fun t ht=>Jet _ (A t ht)) (fun t ht=>(H _ (A t ht)).contDiffAt (d.mem_nhds (A t ht)))
          (fun t ht=>As.1 _ (A t ht)) (fun t ht=>As.2 _ (A t ht))
        simpa only [zx,zero_smul,add_zero] using C.symm
    exact R.trans (Centre z zr zs i I)

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_radial_foot_same_sheet
#print axioms EMClassification.WedgeEdge.gnc_original_actual_radial_null_arcs_produce_complete_radial_row
