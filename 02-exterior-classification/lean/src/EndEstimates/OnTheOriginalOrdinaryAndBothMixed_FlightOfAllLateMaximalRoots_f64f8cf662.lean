import C30RTod6OneActualOpenPositiveMaterialClockSuppliesAllTheNormalizedFillingAnnuliAndAllTheirNativeReadingsOverACompactCapTouchingTheMissingRim
import C30RTod6EveryActualNormalizedPositiveMeridianCapAlreadyReachesTheMissingRimOnOneWholeTrueAngularNeighbourhood
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge TopologicalSpace Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E"=>SpaceTimeModel
local notation "V"=>SpaceModel
local notation "Ω"=>(ℝ×ℝ)
local notation "P"=>(ℝ×Ω)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace C]{τ:ℝ}
 {H:ClassificationInput (M:=M) (S:=S)}

/-- The original ordinary orbit reader, in its own two reciprocal null
units, is the literal reader needed by the compact filling solutions
on the entire positive part of a cap touching the missing face. -/
theorem c30rTod6_the_same_ordinary_unit_clock_of_the_fixed_roster_supplies_the_entire_punctured_support_reader_for_each_of_its_actual_late_filling_annuli
 [ChartedSpace Ω C] (N:RestActualOriginalPhysicalEndReceipt H τ)
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×C))(J:ℝ→ℝ×C→M)(act:StationaryFlow C)(κ σ lo η:ℝ)
 (kp:0<κ)(ep:0<η)(ss:σ^2=1)
 (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,H.flow.eval t (J r v)=J r (v.1+σ*t,act.eval (σ*t) v.2))
 (event:∀s>lo,∀y,(N.product (0,e.symm (s,y))).val=J ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))
 (i:C)(y:Ω)(yt:y∈(chartAt Ω i).target)(raw:Opens E)(atY:c30rTod5LiftArmScreen y∈raw):
 c30rTod6TheOriginalPuncturedMaterialClockWorksOnEveryTruePositiveCompactSupport H N e (chartAt Ω i) act
  (actualArmSpacetimeRead J κ i) raw (Real.sqrt (κ/2)) (Real.sqrt (κ/2))⁻¹ κ σ lo y:=by
 intro K cc
 exact c30rTod6_every_positive_point_of_a_compact_window_reaching_the_ordinary_missing_rim_still_uses_the_identical_original_clock_and_two_strict_physical_axes
    N e J act κ σ lo η kp ep ss flight event i y yt raw atY K cc

/-- Both mixed branches use their counted original mark all the way through
the true chart transition; the cap's positive reader does not evaluate the
target at a fictitious spacetime corner. -/
theorem c30rTod6_the_same_marked_material_clock_of_either_mixed_finite_end_supplies_the_entire_punctured_support_reader_for_its_actual_compact_fillings
 {D:Type*}[TopologicalSpace D](N:RestActualOriginalPhysicalEndReceipt H τ)
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×C))(mark:C≃ₜD)(J:Ω×D→M)(κ η lo:ℝ)(ep:0<η)(act:StationaryFlow C)
 (flight:∀r∈Ioo (0:ℝ) η,∀t w,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
      H.flow.eval t (J ((r,r),mark w))=J ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (act.eval t w)))
 (event:∀s>lo,∀w,(N.product (0,e.symm (s,w))).val=J ((Real.exp (-s),Real.exp (-s)),mark w))
 (i:D)(A:OriginalCountedPhysicalRindlerPatch H J κ i)(u:D)(onU:u∈A.near)
 (raw:Opens E)(atY:c30rTod5LiftArmScreen (A.θ u)∈raw):
 c30rTod6TheOriginalPuncturedMaterialClockWorksOnEveryTruePositiveCompactSupport H N e
  (mark.toOpenPartialHomeomorph.trans A.θ) act A.X raw 1 1 κ 1 lo (A.θ u):=by
 intro K cc
 obtain ⟨e₀,one,W,incl,all⟩:=c30rTod6_every_positive_point_of_a_compact_window_reaching_either_mixed_missing_rim_uses_the_same_original_marked_clock_and_two_strict_physical_axes
    N e mark J κ η lo ep act flight event i A u onU raw atY K cc
 refine ⟨e₀,one,W,incl,?_⟩
 intro ε he z wz t r m f
 obtain ⟨room,deep,angle,ev⟩:=all ε he z wz
 have inside:m∈(mark.toOpenPartialHomeomorph.trans A.θ).target:=by
   exact ⟨angle,Set.mem_univ _⟩
 refine ⟨room,deep,inside,?_⟩
 simpa only [one_mul] using ev

/-- The very same material open set used for the compact maximal fillings
covers the signed-graph flight of every trapped height, on an entire
physical radial-angular neighbourhood. No extra hypothesis about bounded
boost events, and no second material or normalized chart, is needed. -/
theorem c30rTod6_the_same_actual_compact_support_used_to_measure_the_receding_fillings_already_contains_every_signed_positive_flight_needed_to_produce_their_rim_limit
 (μ ν κ ε B:ℝ)(kp:0<κ)(ep:0<ε)(y:Ω)(O:Opens Ω)(yo:y∈O)
 (Z raw:Opens E)(S₀:Set V)(large:closedBall (0:V) 1⊆S₀)
 (maps:MapsTo (fun z=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z) Z (c30rTod6GenuineTwoOpenPositiveAxes raw))
 (box:∀x∈S₀,0<x 0→∀t:ℝ,|t|≤B→actualAxisRepack.symm (t,x)∈Z):
 let C:=fun p:P=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (p-(0,y))
 let D:Set V:=ball (0:V) 1∩{x|0<x 0}
 IsOpen D ∧ D.Nonempty ∧ D⊆closedBall (0:V) 1 ∧ (∀x∈D,0<x 0) ∧
 ∃(O₁:Opens Ω)(r:ℝ),y∈O₁ ∧ (O₁:Set Ω)⊆O ∧ 0<r ∧
  MapsTo C (Ioo (0:ℝ) r×ˢ(O₁:Set Ω)) D ∧
  ∀p∈Ioo (0:ℝ) r×ˢ(O₁:Set Ω),∀t:ℝ,|t|≤B→
   c30rTod6PhysicalNullRelabel μ ν (c30rTod5ActualRegularPositiveFiniteZoom κ ε y (actualAxisRepack.symm (t,C p)))∈
   c30rTod6GenuineTwoOpenPositiveAxes raw:=by
 intro C D
 obtain ⟨op,ne,sm,pos,O₁,r,ang,os,rp,coords⟩:=
   c30rTod6_a_true_positive_normalized_meridian_cap_touches_the_missing_face_in_one_joint_physical_angular_neighbourhood ε ep y O yo
 refine ⟨op,ne,sm,pos,O₁,r,ang,os,rp,coords,?_⟩
 intro p hp t ht
 have inside:C p∈D:=coords hp
 have z:=box (C p) (large (sm inside)) (pos _ inside) t ht
 rw [(c30rTod5_the_true_signed_finite_zoom_reads_both_original_null_units_and_its_actual_regular_clock_on_the_whole_positive_ratio_room μ ν κ ε kp ep y).2.1]
 exact maps z
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_ordinary_unit_clock_of_the_fixed_roster_supplies_the_entire_punctured_support_reader_for_each_of_its_actual_late_filling_annuli
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_marked_material_clock_of_either_mixed_finite_end_supplies_the_entire_punctured_support_reader_for_its_actual_compact_fillings
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_actual_compact_support_used_to_measure_the_receding_fillings_already_contains_every_signed_positive_flight_needed_to_produce_their_rim_limit
