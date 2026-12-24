import C30RSeatEndsTheLocalNormalExponentialWritersOnOneActualPhysicalArmFormOneOriginalPositiveQuadrantAtlasAtEveryPairOfAngularLabelsOfItsSingleGlobalMaterialGaussianR4
import C30RSeatEndsActualSinglePositiveCollar
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
/-- A positive native chart point is in the original DOC, whereas its material
foot is on its genuine horizon. The total exponential therefore cannot have
taken its default value there: an actual geodesic exists. Transporting this
very flight removes any requirement that two independently selected angular
readers have retained the same auxiliary chart/IVP at large stationary time. -/
theorem the_same_real_positive_exterior_arm_flight_is_never_a_default_exponential_and_commutes_with_every_original_stationary_time
    {C:Type*}(H:ClassificationInput (M:=M) (S:=S))(up:Bool)(P:ℝ→C→C)
    (V:ℝ×C→M)(N:(w:ℝ×C)→TVec (V w)):
    let Q:=if up then H else H.horizonTimeReverse
    (∀w,V w∈Q.Hplus)→
    (∀s w,H.stationaryPhase (orientedStationaryTime up s) (V w,N w)=(V (w.1+s,P s w.2),N (w.1+s,P s w.2)))→
    ∀(r:ℝ)(w:ℝ×C),let z:M×SpaceTimeModel:=(V w,r • N w)
      Q.actualExpBase z∈H.outside→
      Q.Flight 1 z (Q.actualExpPhase z) ∧
      ∀s:ℝ,Q.actualExpBase (V (w.1+s,P s w.2),r • N (w.1+s,P s w.2))=
        H.flow.eval (orientedStationaryTime up s) (Q.actualExpBase z):=by
  intro Q horizon motion r w z ext
  have co:Q.outside=H.outside:=by cases up;exact H.horizonTimeReverse_outside;rfl
  have excluded:V w∉Q.outside:=by
    intro foot
    have so:Q.outside∈𝓝 (V w):=Q.actualOutsideOpen.isOpen.mem_nhds foot
    have past:V w∈interior (chronoPast Q.g Q.timeDirection Q.saturatedEnd):=
      mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset so (fun x hx=>hx.1))
    exact (horizon w).1.2 past
  have realFlight:∃p,Q.Flight 1 z p:=by
    by_contra none
    have fallback:Q.actualExpBase z=V w:=by
      change (Q.actualExpPhase z).1 = z.1
      unfold ClassificationInput.actualExpPhase
      split
      · rename_i yes; exact False.elim (none yes)
      · rfl
    exact excluded (by rw [co,←fallback];exact ext)
  obtain ⟨p,hp⟩:=realFlight
  have flight:Q.Flight 1 z (Q.actualExpPhase z):=by rw [Q.actualExpPhase_eq_of_true_flight hp];exact hp
  refine ⟨flight,?_⟩
  intro s
  let u:ℝ×C:=(w.1+s,P s w.2)
  have id:Q.stationaryPhase s (V w,N w)=H.stationaryPhase (orientedStationaryTime up s) (V w,N w):=by cases up <;> rfl
  have both:=id.trans (motion s w)
  have push:Q.stationaryPhase s z=(V u,r • N u):=by
    change (Q.flow.eval s (V w),Q.framePush s (V w) (r • N w))=_
    have v:=congrArg (phaseScale r) both
    exact (congrArg (fun k:SpaceTimeModel=>(Q.flow.eval s (V w),k)) ((Q.framePush s (V w)).map_smul r (N w))).trans v
  have moved:=Q.stationaryPhase_flight s flight
  rw [push] at moved
  have es:Q.flow.eval s=H.flow.eval (orientedStationaryTime up s):=by cases up <;> rfl
  exact (congrArg Prod.fst (Q.actualExpPhase_eq_of_true_flight moved)).trans (congrFun es _)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_real_positive_exterior_arm_flight_is_never_a_default_exponential_and_commutes_with_every_original_stationary_time
