import C30RTod5TheSameFiniteOldMeridianInverseReadsEveryActualOriginalOrbitInItsOwnMovingCorotatingAngleWithoutASecondChartChoiceR4
import C30RTod5TheSamePositiveRegularFiniteMeridianKeepsItsOriginalUncutSectionEventThroughItsActualPhysicalRadiusInverseR2
import C30RTod5TheActualSmoothFiniteRimsInTheirOwnCorotatingAnglePayOneEntireOldJacobiLapseTraceR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "A" => (ℝ×ℝ)
local notation "P3" => (ℝ×A)
variable {Q C:Type*}[TopologicalSpace Q][TopologicalSpace C]

/-- The recut uses the original coordinate x=r cosh(t), with r strictly
positive, on the selected orbit itself. Its small normal coordinate
already forces that orbit into the old deep collar, so the local
lapse reader need not independently assume a deep comparison point. -/
theorem c30rTod5_the_actual_small_regular_meridian_event_recovers_its_old_deep_logarithmic_point_and_its_same_positive_radius_inverse
    (e:OpenPartialHomeomorph Q (ℝ×C))(a:OpenPartialHomeomorph C A)
    (P:ℝ→C→C)(P₀:∀y,P 0 y=y)(Pa:∀s t y,P (s+t) y=P s (P t y))
    (u:Q→ℝ)(h:ℝ×C→ℝ)(κ δ l d B:ℝ)(δp:0<δ)(dl:d<Real.exp (-l))(B0:0≤B)
    (ρ w:P3→ℝ)(O:Set A)(y₀:C):
    let z:=c30rTod5ActualFiniteAngularFoot (a y₀)
    let ζ:=fun p:ℝ×C=>P (u (e.symm p)) p.2
    let θ:=fun p:ℝ×C=>if l<p.1 then κ*u (e.symm p) else 0
    let t:=fun p:P3=>κ*h (-Real.log p.1,a.symm p.2)
    let root:=fun p:P3=>e.symm (-Real.log (ρ p),P (-h (-Real.log (ρ p),a.symm p.2)) (a.symm p.2))
    let U:=Ioo (0:ℝ) (δ/2)×ˢO
    let F:=fun p:ℝ×C=>(Real.exp (-p.1)*Real.cosh (θ p)) • endUnitAxis 0+c30rTod5ActualFiniteAngularFoot (a (ζ p))
    (∀s>l,∀y,h (s,P (u (e.symm (s,y))) y)=u (e.symm (s,y)))→
    (∀p∈U,(ρ p,p.2)∈Ioo (0:ℝ) δ×ˢO ∧
      ρ p*Real.cosh (t (ρ p,p.2))=p.1 ∧ w p=ρ p*Real.sinh (t (ρ p,p.2)) ∧
      ∀r:ℝ, r ∈ Ioo (0:ℝ) δ → r * Real.cosh (t (r,p.2)) = p.1 → r = ρ p)→
    (∀x∈ball z d,0<x 0→c30rTod5ActualRegularOldFiniteSpatialSlots x∈U)→
    (∀p∈e.target,l<p.1→|κ*u (e.symm p)|≤B)→
    (∀p∈e.target,ζ p∈a.source→|θ p|≤B) ∧
    (∀p∈e.target,ζ p∈a.source→F p∈ball z d→
      let x:=c30rTod5ActualRegularOldFiniteSpatialSlots (F p)
      l<p.1 ∧ 0<F p 0 ∧ ρ x=Real.exp (-p.1) ∧ root x=e.symm p ∧
      w x=Real.exp (-p.1)*Real.sinh (κ*u (e.symm p))) :=by
  intro z ζ θ t root U F forward inv inU bound
  constructor
  · intro p pe _
    by_cases late:l<p.1
    · rw [show θ p=κ*u (e.symm p) from if_pos late]
      exact bound p pe late
    · simpa only [θ,if_neg late,abs_zero] using B0
  intro p pe aS pf x
  let r:=Real.exp (-p.1)
  have rp:0<r:=Real.exp_pos _
  have f0:F p 0=r*Real.cosh (θ p):=by
    simp [F,r,c30rTod5ActualFiniteAngularFoot,endUnitAxis]
  have fpos:0<F p 0:=f0.symm ▸ mul_pos rp (Real.cosh_pos _)
  have rle:r≤F p 0:=by
    rw [f0]
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left (Real.one_le_cosh (θ p)) rp.le)
  have z0:z 0=0:=by simp [z,c30rTod5ActualFiniteAngularFoot,endUnitAxis]
  have hdist:F p 0≤dist (F p) z:=by
    rw [dist_eq_norm]
    simpa only [PiLp.sub_apply,z0,sub_zero,Real.norm_eq_abs,abs_of_pos fpos] using PiLp.norm_apply_le (F p-z) (0:Ix3)
  have rsmall:r<Real.exp (-l):=rle.trans_lt (hdist.trans_lt ((mem_ball.mp pf).trans dl))
  have late:l<p.1:=neg_lt_neg_iff.mp (Real.exp_lt_exp.mp rsmall)
  have live:x∈U:=inU (F p) pf fpos
  have tcut:θ p=κ*u (e.symm p):=if_pos late
  have xread:x=(r*Real.cosh (κ*u (e.symm p)),a (ζ p)):=by
    change c30rTod5ActualRegularOldFiniteSpatialSlots (F p)=_
    rw [show F p=(r*Real.cosh (κ*u (e.symm p)))•endUnitAxis 0+c30rTod5ActualFiniteAngularFoot (a (ζ p)) by simp only [F,r,tcut]]
    ext <;> simp [c30rTod5ActualRegularOldFiniteSpatialSlots,c30rTod5ActualFiniteAngularFoot,endUnitAxis]
  have rδ:r∈Ioo (0:ℝ) δ:=⟨rp,rle.trans_lt (live.1.2.trans (half_lt_self δp))⟩
  have result:=c30rTod5_the_same_finite_meridian_recovers_every_original_orbit_point_by_its_true_moving_angle_and_exact_positive_radius_inverse
    e a P P₀ Pa u h κ δ l ρ w O forward inv p late aS rδ (xread ▸ live)
  exact ⟨late,fpos,by simpa only [xread,r,ζ] using result.1,by simpa only [xread,r,ζ,root] using result.2.1,
    by simpa only [xread,r,ζ] using result.2.2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_small_regular_meridian_event_recovers_its_old_deep_logarithmic_point_and_its_same_positive_radius_inverse
