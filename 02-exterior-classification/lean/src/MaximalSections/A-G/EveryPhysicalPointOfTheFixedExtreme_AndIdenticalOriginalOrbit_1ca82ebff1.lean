import C30RTod5OneOriginalPhysicalZoomReadsAllActualLateExtremeRoofsOnTheirBufferedUncutDepthWindowsAndTheirSameGaussianEvents

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix
open Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci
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
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- Comparison sphere membership is checked at the material angle of the
actual original orbit, but the elliptic price belongs to the moved
fixed-alpha foot of its own root. The two points are related by the true
original angular actions, not identified by a smallness hypothesis. -/
theorem c30rTod5_each_original_extreme_comparison_orbit_has_the_true_moved_alpha_center_in_the_same_retained_fixed_radius_graph
    (e:OpenPartialHomeomorph Q (ℝ×C))(P:StationaryFlow C)(Φ:C×ℝ→C)
    (Φ₀:∀y,Φ (y,0)=y)(Φa:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (σ ε:ℝ)(ss:σ^2=1)(ep:0<ε)(u:Q→ℝ)(h:ℝ×C→ℝ)
    (p:Q)(pp:p∈e.source)(same:(e p).1= -Real.log ε):
    let d:= -Real.log ε
    let y:=(e p).2
    let f:=σ*u p
    let α:=Φ (P.eval f y,ε*f)
    h (d,α)=f→
    ∀i:C,α∈(chartAt Ω i).source→
      let a:=chartAt Ω i
      let v:V→ℝ:=fun x=>ε*h (-Real.log (ε*x 0),a.symm (x 1,x 2))
      let x:V:=WithLp.toLp 2 ![1,(a α).1,(a α).2]
      let z:=actualGraphTiltedRepackImmersion v x
      x 0=1 ∧ (x 1,x 2)=a α ∧
      (c30rTod5CanonicalTravelSlots z).1=v x ∧
      (c30rTod5CanonicalTravelSlots z).2.1=1 ∧
      (c30rTod5CanonicalTravelSlots z).2.2=a α ∧
      let r:=ε*(c30rTod5CanonicalTravelSlots z).2.1
      let t:=(c30rTod5CanonicalTravelSlots z).1/ε
      let β:=Φ (a.symm (c30rTod5CanonicalTravelSlots z).2.2,
        -((c30rTod5CanonicalTravelSlots z).2.1*(c30rTod5CanonicalTravelSlots z).1))
      let q:=e.symm (-Real.log r,P.eval (-t) β)
      r=ε ∧ t=f ∧ β=P.eval f y ∧ q=p ∧ σ*t=u p:=by
  intro d y f α hα i ai a v x z
  have x0:x 0=1:=rfl
  have xa:(x 1,x 2)=a α:=by rfl
  have slots:c30rTod5CanonicalTravelSlots z=(v x,x 0,(x 1,x 2)):=by
    change c30rTod5CanonicalTravelSlots (actualAxisRepack.symm (v x,x))=_
    rfl
  have s0:(c30rTod5CanonicalTravelSlots z).1=v x:=congrArg Prod.fst slots
  have s1:(c30rTod5CanonicalTravelSlots z).2.1=1:=(congrArg (fun w:ℝ×ℝ×Ω=>w.2.1) slots).trans x0
  have s2:(c30rTod5CanonicalTravelSlots z).2.2=a α:=(congrArg (fun w:ℝ×ℝ×Ω=>w.2.2) slots).trans xa
  refine ⟨x0,xa,s0,s1,s2,?_⟩
  intro r t β q
  have ev:v x=ε*f:=by
    change ε*h (-Real.log (ε*x 0),a.symm (x 1,x 2))=_
    rw [x0,mul_one,xa,a.left_inv ai]
    exact congrArg (fun t:ℝ=>ε*t) hα
  have rr:r=ε:=by dsimp only [r];rw [s1,mul_one]
  have tt:t=f:=by
    change (c30rTod5CanonicalTravelSlots z).1/ε=f
    rw [s0,ev]
    exact (div_eq_iff ep.ne').2 (mul_comm ε f)
  have bv:β=P.eval f y:=by
    dsimp only [β]
    rw [s2,a.left_inv ai,s1,s0,ev,one_mul]
    change Φ (Φ (P.eval f y,ε*f),-(ε*f))=P.eval f y
    rw [←Φa,add_neg_cancel,Φ₀]
  have atQ:q=p:=by
    dsimp only [q]
    rw [rr,tt,bv,←P.add,neg_add_cancel,P.zero]
    have a:(-Real.log ε,y)=e p:=Prod.ext same.symm rfl
    rw [a,e.left_inv pp]
  have ht:σ*t=u p:=by
    rw [tt]
    change σ*(σ*u p)=u p
    rw [←mul_assoc,←pow_two,ss,one_mul]
  exact ⟨rr,tt,bv,atQ,ht⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_each_original_extreme_comparison_orbit_has_the_true_moved_alpha_center_in_the_same_retained_fixed_radius_graph
