import C30RTod5TheSameActualSpacelikeFiniteMeridianProducesItsOwnRegularPositiveHalfGraphBeforeOddReflectionR3
import C30RTod5TheTruePositiveNormalZoomIntoTheActualExteriorUsesItsOwnSmoothSubtypeWriterAndExactOriginalMetric
import C30RTod5TheLiteralFiniteNormalAndAngularZoomReadsTheSameOriginalTimeInItsRegularSignedPhysicalRoomR3

namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

/-- The actual meridian inverse produces the same regular graph as the
scaled roof, not just at the point where the angle was measured. Its
true spatial rechart is the spatial component of this very material
flight, so all tangent legs can subsequently be transported. -/
theorem c30rTod5_the_same_registered_finite_meridian_and_scaled_roof_agree_throughout_the_actual_regular_regraph_germ
    (h:V→ℝ)(w ρ t:ℝ×Ω→ℝ)(ε κ d:ℝ)(y:Ω)(U:Set Ω)(x:V):
    let F:=c30rTod5ActualRegularPositiveFiniteZoom κ ε y
    let j:=actualGraphTiltedRepackImmersion h
    let extract:=fun a:V=>(a 0,(a 1,a 2))
    let r:=fun a:V=>ε*a 0
    let θ:=fun a:V=>(y.1+ε*a 1,y.2+ε*a 2)
    let v:=w∘extract
    let jreg:=actualGraphTiltedRepackImmersion v
    let reg:=fun a:V=>(actualAxisRepack (F (j a))).2
    (∀ᶠ a in 𝓝 x,
      (r a,θ a)∈Ioo (0:ℝ) d×ˢU ∧
      (r a*Real.cosh (κ*h a),θ a)∈Ioo (0:ℝ) (d/2)×ˢU ∧
      t (r a,θ a)=κ*h a) →
    (∀p∈Ioo (0:ℝ) (d/2)×ˢU,
      w p=ρ p*Real.sinh (t (ρ p,p.2)) ∧
      ∀a∈Ioo (0:ℝ) d,a*Real.cosh (t (a,p.2))=p.1→a=ρ p) →
    (F∘j)=ᶠ[𝓝 x](jreg∘reg):=by
  intro F j extract r θ v jreg reg near inverse
  filter_upwards [near] with a ha
  let p:ℝ×Ω:=(r a*Real.cosh (κ*h a),θ a)
  have inv:=inverse p ha.2.1
  have rBack:r a=ρ p:=inv.2 (r a) ha.1.1 (by change _=r a*Real.cosh (κ*h a);rw [ha.2.2])
  have c0:w p=r a*Real.sinh (κ*h a):=by
    rw [inv.1,←rBack]
    change r a*Real.sinh (t (r a,θ a))=_
    rw [ha.2.2]
  obtain ⟨t0,T⟩:=c30rLead14_actualAxisRepack_symm_reads_all_slots (h a,a)
  have z0:axisRead 0 (j a)=h a:=t0
  have z1:axisRead 1 (j a)=a 0:=T 0
  have z2:axisRead 2 (j a)=a 1:=T 1
  have z3:axisRead 3 (j a)=a 2:=T 2
  have col0:axisRead 0 (F (j a))=r a*Real.sinh (κ*h a):=by
    change (ε*axisRead 1 (j a))*Real.sinh (κ*axisRead 0 (j a))=_
    rw [z0,z1]
  have col1:axisRead 1 (F (j a))=r a*Real.cosh (κ*h a):=by
    change (ε*axisRead 1 (j a))*Real.cosh (κ*axisRead 0 (j a))=_
    rw [z0,z1]
  have col2:axisRead 2 (F (j a))=(θ a).1:=by
    change y.1+ε*axisRead 2 (j a)=_
    rw [z2]
  have col3:axisRead 3 (F (j a))=(θ a).2:=by
    change y.2+ε*axisRead 3 (j a)=_
    rw [z3]
  have read:extract (reg a)=p:=Prod.ext col1 (Prod.ext col2 col3)
  change F (j a)=actualAxisRepack.symm (v (reg a),reg a)
  apply actualAxisRepack.injective
  rw [actualAxisRepack.apply_symm_apply]
  apply Prod.ext
  · change axisRead 0 (F (j a))=w (extract (reg a))
    rw [col0,read,c0]
  · rfl

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_registered_finite_meridian_and_scaled_roof_agree_throughout_the_actual_regular_regraph_germ
