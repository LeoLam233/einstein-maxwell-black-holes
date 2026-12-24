import C30RTod5TheActuallySelectedExtremeGaussianWriterAtTheSameSmallFixedAlphaRoofHitsItsOriginalOldGraphEvent

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Every actual old angular label is seen by the same fixed-alpha
roof at its own genuinely scaled central radius. The rapid original
stationary motion and the slow material rotation are undone in the
correct order, so the orbit point used in the native Jacobi book is
unchanged even far down the end. -/
theorem c30rTod5_the_actual_old_orbit_at_every_deep_logarithmic_point_returns_as_the_central_radius_of_its_same_fixed_alpha_regraph
    {Q Y:Type*}[TopologicalSpace Q][TopologicalSpace Y]
    (e:OpenPartialHomeomorph Q (ℝ×Y))(P:ℝ→Y→Y)(Φ:Y×ℝ→Y)
    (zeroP:∀y,P 0 y=y)(addP:∀s t y,P (s+t) y=P s (P t y))
    (zeroΦ:∀y,Φ (y,0)=y)(addΦ:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (u:Q→ℝ)(h:ℝ×Y→ℝ)(σ l:ℝ)
    (read:∀p∈e.target,l<p.1→
      h (p.1,Φ (P (σ*u (e.symm p)) p.2,Real.exp (-p.1)*(σ*u (e.symm p))))=
        σ*u (e.symm p)):
    ∀q∈e.source,l<(e q).1→
      let d:=(e q).1
      let y:=(e q).2
      let r:=Real.exp (-d)
      let α:=Φ (P (σ*u q) y,r*(σ*u q))
      let v:=r*h (d,α)
      h (d,α)=σ*u q ∧
      Φ (α,-((1:ℝ)*v))=P (σ*u q) y ∧
      e.symm (-Real.log (r*(1:ℝ)),P (-(v/r)) (Φ (α,-((1:ℝ)*v))))=q:=by
  intro q qS late d y r α v
  have path:h (d,α)=σ*u q:=by
    have p:=read (e q) (e.map_source qS) late
    rw [e.left_inv qS] at p
    exact p
  have vread:v=r*(σ*u q):=congrArg (fun a:ℝ=>r*a) path
  have rr:0<r:=Real.exp_pos _
  have un:Φ (α,-((1:ℝ)*v))=P (σ*u q) y:=by
    change Φ (Φ (P (σ*u q) y,r*(σ*u q)),-((1:ℝ)*v))=_
    rw [vread,one_mul,←addΦ,add_neg_cancel,zeroΦ]
  have rt:v/r=σ*u q:=by
    rw [vread]
    field_simp [rr.ne']
  have dep:-Real.log (r*(1:ℝ))=d:=by
    change -Real.log (Real.exp (-d)*1)=d
    rw [mul_one,Real.log_exp,neg_neg]
  refine ⟨path,un,?_⟩
  rw [un,rt,dep,←addP,neg_add_cancel,zeroP]
  exact (congrArg e.symm (Prod.eta (e q))).trans (e.left_inv qS)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_old_orbit_at_every_deep_logarithmic_point_returns_as_the_central_radius_of_its_same_fixed_alpha_regraph
