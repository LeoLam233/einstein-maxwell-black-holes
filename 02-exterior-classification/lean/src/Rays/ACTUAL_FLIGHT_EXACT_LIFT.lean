import RAY_ACTUAL_FLIGHT_NORMAL_LEG_R3
import RAY_ACTUAL_PAST_TIME_JET
import GEODESIC_ACTUAL_LIFTED_RADIAL_PIECE_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
noncomputable section

namespace NormalLeg
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y : actualPathClassCover x0} (L : H.NormalLeg x0 x y)

theorem flight_exact_lifted {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc (0:ℝ) r) :
    let z := L.lifted (r⁻¹*t)
    ∃ w : SpaceTimeModel,
      H.Flight t (phaseScale r⁻¹ L.srcPhase) (H.coverPoint x0 z,w) ∧
      H.Flight (r-t) (H.coverPoint x0 z,w) (phaseScale r⁻¹ L.dstPhase) ∧
      H.coverReach x0 x z ∧ H.coverReach x0 z y ∧ (0 < t → z ≠ x) ∧ (t < r → z ≠ y) := by
  let q := L.D.center
  let a := fun u => geodesicStateScale r⁻¹ (L.arc (r⁻¹*u))
  let c := phaseOut q ∘ a
  have htime : MapsTo (fun u => r⁻¹ * u) (Icc (0:ℝ) r) (Icc 0 1) := by
    intro u hu
    refine ⟨mul_nonneg (inv_nonneg.mpr hr.le) hu.1,?_⟩
    calc
      r⁻¹*u ≤ r⁻¹*r := mul_le_mul_of_nonneg_left hu.2 (inv_nonneg.mpr hr.le)
      _ = 1 := inv_mul_cancel₀ hr.ne'
  have ha : TrueGeodesicArc L.D.G L.D.O a (Icc (0:ℝ) r) :=
    trueGeodesicArc_scale _ _ _ _ _ _ L.arc_true htime
  have hg (u : ℝ) (hu : u ∈ Icc (0:ℝ) r) : H.GeoAt c u :=
    geoAt_out (L.D.sub (ha u hu).1) (ha u hu).2
  have hstart : c 0 = phaseScale r⁻¹ L.srcPhase := by
    have htarget := L.D.sub (ha 0 (left_mem_Icc.mpr hr.le)).1
    change (L.arc (r⁻¹*0)).1 ∈ (extChartAt STModel q).target at htarget
    change phaseOut q (geodesicStateScale r⁻¹ (L.arc (r⁻¹*0))) = _
    rw [phaseOut_scale_of_target _ _ _ htarget,mul_zero,L.arc_zero]
    change phaseScale r⁻¹ (phaseOut q L.startState) = _
    rw [← L.srcPhase_eq,phaseOut_in _ (L.D.at_source L.src)]
  have hfinish : c r = phaseScale r⁻¹ L.dstPhase := by
    have htarget := L.D.sub (ha r (right_mem_Icc.mpr hr.le)).1
    change (L.arc (r⁻¹*r)).1 ∈ (extChartAt STModel q).target at htarget
    change phaseOut q (geodesicStateScale r⁻¹ (L.arc (r⁻¹*r))) = _
    rw [phaseOut_scale_of_target _ _ _ htarget,inv_mul_cancel₀ hr.ne',L.arc_one]
    change phaseScale r⁻¹ (phaseOut q L.stopState) = _
    rw [← L.dstPhase_eq,phaseOut_in _ (L.D.at_source L.dst)]
  let z := L.lifted (r⁻¹*t)
  have hz : c t = (H.coverPoint x0 z,(c t).2) :=
    Prod.ext (L.physical_eq (htime ht)) rfl
  have hp : H.Flight t (phaseScale r⁻¹ L.srcPhase) (c t) :=
    ⟨ht.1,c,hstart,rfl,fun u hu => hg u ⟨hu.1,hu.2.trans ht.2⟩⟩
  have hq := subFlight_suffix hg ht
  rw [hfinish,hz] at hq
  rw [hz] at hp
  obtain ⟨hx,hy⟩ := L.lifted_between _ (htime ht)
  refine ⟨(c t).2,hp,hq,hx,hy,?_,?_⟩
  · intro htr he
    have hEq : r⁻¹*t = 0 :=
      L.lifted_injective (htime ht) (left_mem_Icc.mpr zero_le_one) (he.trans L.lifted_zero.symm)
    exact (mul_pos (inv_pos.mpr hr) htr).ne' hEq
  · intro htr he
    have hEq : r⁻¹*t = 1 :=
      L.lifted_injective (htime ht) (right_mem_Icc.mpr zero_le_one) (he.trans L.lifted_one.symm)
    have hlt : r⁻¹*t < r⁻¹*r := mul_lt_mul_of_pos_left htr (inv_pos.mpr hr)
    rw [inv_mul_cancel₀ hr.ne',hEq] at hlt
    exact (lt_irrefl _ hlt)

end NormalLeg
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.NormalLeg.flight_exact_lifted
