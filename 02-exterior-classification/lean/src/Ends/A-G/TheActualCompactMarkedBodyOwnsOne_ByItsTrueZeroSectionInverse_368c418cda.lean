import C30RSeatEndsTheActualObserverNormalizedNormalExponentialOfOneCompactMaterialCornerBodyHasAUniformSignedSquareOfPhysicalFourDimensionalLocalInversesR3
open Set Function Filter Metric Topology
open scoped Manifold Topology ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- The physical normal coordinates of this very observer, as observed in
the actual given double mark. The scales need not be constant across angles. -/
def SameOriginalMaterialObserverLegReading
    (H:ClassificationInput (M:=M) (S:=S))
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(l:H.originalPhysicalSeparatedDoubleSurface):Prop:=
  let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point
  let A:=B l;let Y:=OriginalCornerTransversePlane A.room.axis;let p:=q l;let e:=extChartAt STModel p
  let Q:=A.room.actualAngularLipImmersion;let η:=A.room.actualDoubleAngle∘q
  let col:=fun (i:Bool)(y:Y)=>fderiv ℝ (e∘(A.foot i).flow) (y,0) ((0,1):Y×ℝ)
  ∃a b:Y→ℝ,ContDiffAt ℝ ∞ a 0 ∧ ContDiffAt ℝ ∞ b 0 ∧ 0<a 0 ∧ 0<b 0 ∧ η l=0 ∧ ContinuousAt η l ∧
    ∀ᶠ m:X in 𝓝 l,∀u v:ℝ,originalCornerNormalPhase q (fun m=>(B m).gaugedOutgoing (h m))
       (fun m=>(B m).gaugedIncoming (h m)) m u v=
      (Q (η m),chartBackward p (Q (η m)) (u • (a (η m) • col true (η m))+v • (b (η m) • col false (η m))))


/-- This source supplies the observer together with BOTH transverse leg
measurements of its own true physical normal exponential, on the same
compact set.  Its coordinate origins need not form the whole actual
angular surface or come from a periodic stationary flow. -/
theorem one_physical_observer_on_a_compact_angular_set_gives_both_its_original_leg_readings_and_the_true_spacetime_inverse_at_each_centre
    (H:ClassificationInput (M:=M) (S:=S))(K:Set H.originalPhysicalSeparatedDoubleSurface)
    (kc:IsCompact K)(B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val):
    let X:=H.originalPhysicalSeparatedDoubleSurface; let q:=fun m:X=>m.val.point
    ∃h:X→ℝ,(∀m,0<h m) ∧ ∀m∈K,SameOriginalMaterialObserverLegReading H B h m ∧
      let phase:=originalCornerNormalPhase q (fun y=>(B y).gaugedOutgoing (h y)) (fun y=>(B y).gaugedIncoming (h y))
      MaterialRoomAt (fun z:ℝ×ℝ×X=>H.actualExpBase (phase z.2.2 z.1 z.2.1)) (0,0,m):=by
  classical
  intro X q
  obtain ⟨ch,O,W,h,man,qs,ps,iso,oo,ko,ws,hp,unit,gain,read⟩:=
    there_is_a_single_physical_moving_boost_system_with_two_smooth_observer_normalized_axis_fields_on_an_open_region_containing_any_original_compact_material_family H K kc B
  letI : ChartedSpace (ℝ×ℝ) X := ch
  letI : IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ X := man
  refine ⟨h,hp,?_⟩
  intro m hm
  obtain ⟨a,b,da,db,ap,bp,eq,dr,rows⟩:=(read m (ko ⟨m,hm,rfl⟩)).2
  exact ⟨⟨a,b,da,db,ap,bp,eq,dr.continuousAt,rows⟩,
    a_single_original_registered_material_normal_chart_in_its_observer_gauge_has_its_four_dimensional_inverse_on_the_actual_separated_angular_body B h m a b da db ap bp eq rows⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_physical_observer_on_a_compact_angular_set_gives_both_its_original_leg_readings_and_the_true_spacetime_inverse_at_each_centre
