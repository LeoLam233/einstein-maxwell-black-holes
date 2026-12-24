import C30RSeatEndsEveryPartlyMissingOriginalFiniteComponentOfTheActualDegreeSectionOwnsOneUniformFourDimensionalNormalTubeWhoseEveryPositivePointIsInTheOriginalExteriorR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

def theGenuineMarkedMiddleGain {H:ClassificationInput (M:=M) (S:=S)}
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(s:ℝ)(m:H.originalPhysicalSeparatedDoubleSurface):ℝ:=
    let v:=H.originalDoubleKillingLabel s m
    2*H.g v.val.point (H.framePush s m.val.point ((B m).gaugedOutgoing (h m))) ((B v).gaugedIncoming (h v))

/-- Membership in the physical exterior excludes the default total expon­ential:
a point of the genuine physical bifurcation surface is on its future frontier. -/
theorem on_the_actual_attained_material_middle_every_exterior_value_of_its_registered_normal_exponential_translates_with_the_true_stationary_clock_and_measured_gain
    {H:ClassificationInput (M:=M) (S:=S)}
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(hp:∀m,0<h m)(sys:TrueMeasuredBoostSystem H B):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let P:=H.originalDoubleKillingLabel
    let J:=fun (m:X)(A B':ℝ)=>H.actualExpBase (m.val.point,A • (B m).gaugedOutgoing (h m)+B' • (B m).gaugedIncoming (h m))
    let g:=theGenuineMarkedMiddleGain B h
    (∀s m,0<g s m) ∧ (∀m,g 0 m=1) ∧ (∀t s m,g (t+s) m=g s m*g t (P s m)) ∧
      ∀s m A B',J m A B'∈H.outside→H.flow.eval s (J m A B')=J (P s m) (g s m*A) (B'/g s m):=by
  classical
  intro X P J g
  obtain ⟨_,move,zero,add,_,transport,_,_⟩:=sys h hp
  refine ⟨fun s m=>(move s m).1,zero,add,?_⟩
  intro s m A B' ext
  let z:M×SpaceTimeModel:=(m.val.point,A • (B m).gaugedOutgoing (h m)+B' • (B m).gaugedIncoming (h m))
  have excl:m.val.point∉H.outside:=by
    intro inside
    have nb:H.outside∈𝓝 m.val.point:=H.actualOutsideOpen.isOpen.mem_nhds inside
    exact m.property.1.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset nb (fun p h=>h.1)))
  have realFlight:∃p,H.Flight 1 z p:=by
    by_contra none
    have fallback:H.actualExpBase z=z.1:=by
      change (H.actualExpPhase z).1=z.1
      unfold ClassificationInput.actualExpPhase
      split
      · rename_i yes;exact False.elim (none yes)
      · rfl
    have bot:z.1∈H.outside:=by rw [←fallback];exact ext
    exact excl bot
  obtain ⟨p,flight⟩:=realFlight
  have r: J (P s m) (g s m*A) ((g s m)⁻¹*B')=H.flow.eval s (J m A B') :=(transport s m A B' p flight).2
  simpa only [div_eq_inv_mul] using r.symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.on_the_actual_attained_material_middle_every_exterior_value_of_its_registered_normal_exponential_translates_with_the_true_stationary_clock_and_measured_gain
