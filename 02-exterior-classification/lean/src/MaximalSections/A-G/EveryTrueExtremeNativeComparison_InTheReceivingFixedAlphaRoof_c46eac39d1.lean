import C30RTod5EveryPhysicalPointOfTheFixedExtremeComparisonSphereHasItsOwnActualMovedAlphaFootAndIdenticalOriginalOrbit
import C30RTod5TheTrueFixedAlphaSpatialComparisonBallReceivesAnActualOpenNeighborhoodOfItsOwnOriginalAngularFootR2

namespace EMClassification.Tod4
open Set Filter Function Topology Metric ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  [TopologicalSpace C][ChartedSpace Ω C]
  {H:ClassificationInput (M:=M) (S:=S)}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- A point at the genuine fixed comparison radius is inspected at its
own moved alpha, never at its stationary written label unless they
coincide. The height identification comes from the same native root's
actual whole-angle roof. Both the quotient point and the differential
of the original unscaled clock are therefore the exact ones required
for transporting the material observation back to the native sphere. -/
theorem c30rTod5_the_same_native_extreme_comparison_point_and_its_own_true_roof_are_identified_by_the_actual_moved_foot_and_unscaled_clock
    (e:OpenPartialHomeomorph Q (ℝ×C))(P:StationaryFlow C)(Φ:C×ℝ→C)
    (Φ₀:∀y,Φ (y,0)=y)(Φa:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (σ ε:ℝ)(sig:σ^2=1)(ep:0<ε)(u:Q→ℝ)(h:ℝ×C→ℝ)
    (p:Q)(pp:p∈e.source)(rp:(e p).1= -Real.log ε):
    let d:= -Real.log ε
    let y:=(e p).2
    let f:=σ*u p
    let α:=Φ (P.eval f y,ε*f)
    (∀y:C,let f:=σ*u (e.symm (d,y))
        h (d,Φ (P.eval f y,Real.exp (-d)*f))=f)→
    ∀i:C,α∈(chartAt Ω i).source→
      let a:=chartAt Ω i
      let F:=c30rTod5CanonicalTravelSlots
      let w:=fun x:V=>ε*h (-Real.log (ε*x 0),a.symm (x 1,x 2))
      let x:=c30rTod5ExtremeRatioOneSpatialFoot (a α)
      let z:=actualGraphTiltedRepackImmersion w x
      let time:=fun z:E=>σ*((F z).1/ε)
      let θ:=fun z:E=>Φ (a.symm (F z).2.2,-((F z).2.1*(F z).1))
      let q:=fun z:E=>e.symm (-Real.log (ε*(F z).2.1),P.eval (-((F z).1/ε)) (θ z))
      q z=p ∧ time z=u p ∧ fderiv ℝ time z=(σ/ε)•axisRead 0:=by
  intro d y f α trace i ia a F w x z time θ q
  have ry:(d,y)=e p:=Prod.ext rp.symm rfl
  have er:e.symm (d,y)=p:=by rw [ry,e.left_inv pp]
  have s0:Real.exp (-d)=ε:=by dsimp only [d];rw [neg_neg,Real.exp_log ep]
  have hh:h (d,α)=f:=by
    have Hy:=trace y
    change h (d,Φ (P.eval (σ*u (e.symm (d,y))) y,Real.exp (-d)*(σ*u (e.symm (d,y)))))=
      σ*u (e.symm (d,y)) at Hy
    rw [s0,er] at Hy
    exact Hy
  have foot:=c30rTod5_each_original_extreme_comparison_orbit_has_the_true_moved_alpha_center_in_the_same_retained_fixed_radius_graph
    e P Φ Φ₀ Φa σ ε sig ep u h p pp rp hh i ia
  have sameX:x=WithLp.toLp 2 ![1,(a α).1,(a α).2]:=
    c30rTod5_the_ratio_one_spatial_foot_is_the_literal_native_coordinate_vector (a α)
  have qtime:q z=p ∧ time z=u p:=by
    obtain ⟨_,_,_,_,_,_,_,_,qq,tt⟩:=foot
    have Q₀:q (actualGraphTiltedRepackImmersion w (WithLp.toLp 2 ![1,(a α).1,(a α).2]))=p:=qq
    have T₀:time (actualGraphTiltedRepackImmersion w (WithLp.toLp 2 ![1,(a α).1,(a α).2]))=u p:=tt
    change q (actualGraphTiltedRepackImmersion w x)=p ∧ time (actualGraphTiltedRepackImmersion w x)=u p
    rw [sameX]
    exact ⟨Q₀,T₀⟩
  refine ⟨qtime.1,qtime.2,?_⟩
  have timeEq:time=(fun z:E=>((σ/ε)•axisRead 0) z):=by
    funext z
    have zz:(F z).1=axisRead 0 z:=rfl
    dsimp only [time]
    rw [zz,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  rw [timeEq]
  exact (((σ/ε)•axisRead 0):E→L[ℝ]ℝ).fderiv

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_native_extreme_comparison_point_and_its_own_true_roof_are_identified_by_the_actual_moved_foot_and_unscaled_clock
