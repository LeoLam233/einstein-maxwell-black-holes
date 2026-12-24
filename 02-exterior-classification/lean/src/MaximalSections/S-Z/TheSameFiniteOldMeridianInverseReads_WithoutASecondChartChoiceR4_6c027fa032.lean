import C30RTod5TheSamePositiveRegularFiniteMeridianKeepsItsOriginalUncutSectionEventThroughItsActualPhysicalRadiusInverseR2

namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "A" => (ℝ×ℝ)
local notation "P3" => (ℝ×A)
local notation "V" => SpaceModel

/-- The positive regular meridian inverse recovers the same
original orbit point, not the zero-time angle mistaken for the
co-rotating angle. In particular an arbitrary original point in
the actual old logarithmic collar is covered by the physical
regular graph on its own co-rotating angular reader. -/
theorem c30rTod5_the_same_finite_meridian_recovers_every_original_orbit_point_by_its_true_moving_angle_and_exact_positive_radius_inverse
    {Q Y:Type*}[TopologicalSpace Q][TopologicalSpace Y]
    (e:OpenPartialHomeomorph Q (ℝ×Y))(a:OpenPartialHomeomorph Y A)
    (P:ℝ→Y→Y)(P₀:∀y,P 0 y=y)(Pa:∀s t y,P (s+t) y=P s (P t y))
    (u:Q→ℝ)(h:ℝ×Y→ℝ)(k d l:ℝ)
    (ρ w:P3→ℝ)(O:Set A):
    let t:=fun p:P3=>k*h (-Real.log p.1,a.symm p.2)
    let root:=fun p:P3=>e.symm (-Real.log (ρ p),P (-h (-Real.log (ρ p),a.symm p.2)) (a.symm p.2))
    let Vpos:=Ioo (0:ℝ) (d/2)×ˢO
    (∀s>l,∀y,h (s,P (u (e.symm (s,y))) y)=u (e.symm (s,y))) →
    (∀p∈Vpos,(ρ p,p.2)∈Ioo (0:ℝ) d×ˢO ∧
      ρ p*Real.cosh (t (ρ p,p.2))=p.1 ∧
      w p=ρ p*Real.sinh (t (ρ p,p.2)) ∧
      (∀r:ℝ, r∈Ioo (0:ℝ) d → r*Real.cosh (t (r,p.2)) = p.1 → r = ρ p)) →
    ∀p:ℝ×Y,l<p.1→
      let q:=e.symm p
      let y:=P (u q) p.2
      let r:=Real.exp (-p.1)
      let z:=a y
      let x:=r*Real.cosh (k*u q)
      y ∈ a.source → r ∈ Ioo (0:ℝ) d → (x,z) ∈ Vpos →
      ρ (x,z)=r ∧ root (x,z)=q ∧ w (x,z)=r*Real.sinh (k*u q):=by
  intro t root Vpos reads inv p late q y r z x ys rs X
  have deep:-Real.log r=p.1:=by
    dsimp only [r]
    rw [Real.log_exp,neg_neg]
  have ang:a.symm z=y:=a.left_inv ys
  have he:h (-Real.log r,a.symm z)=u q:=by rw [deep,ang];exact reads p.1 late p.2
  have cal:t (r,z)=k*u q:=by change k*h (-Real.log r,a.symm z)=_; rw [he]
  obtain ⟨_,_,value,H⟩:=inv (x,z) X
  have rr:r=ρ (x,z):=H r rs (by change r*Real.cosh (t (r,z))=x;rw [cal])
  change ρ (x,z)=r ∧ root (x,z)=q ∧ w (x,z)=r*Real.sinh (k*u q)
  refine ⟨rr.symm,?_,?_⟩
  · change e.symm (-Real.log (ρ (x,z)),P (-h (-Real.log (ρ (x,z)),a.symm z)) (a.symm z))=q
    rw [←rr,he,ang,deep]
    have P₁:P (-u q) y=p.2:=by
      change P (-u q) (P (u q) p.2)=p.2
      rw [←Pa,neg_add_cancel,P₀]
    rw [P₁]
  · rw [value]
    change ρ (x,z)*Real.sinh (t (ρ (x,z),z))=r*Real.sinh (k*u q)
    rw [←rr,cal]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_finite_meridian_recovers_every_original_orbit_point_by_its_true_moving_angle_and_exact_positive_radius_inverse
