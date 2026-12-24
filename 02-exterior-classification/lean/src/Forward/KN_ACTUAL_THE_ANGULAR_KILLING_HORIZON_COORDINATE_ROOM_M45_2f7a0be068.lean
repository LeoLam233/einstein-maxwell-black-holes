import integration_tod3.RecoveryActualSpatialPoincare

/-! For a non-round horizon angular metric (E,F;F,G), the three
Killing equations imply div(rho*Y)=0 with rho=sqrt(EG-F^2).
Equivalently the true area contraction (-rho*v,rho*u) is closed.
No axisymmetry, roundness, or zero of Y is assumed here. -/
namespace EMClassification.Tod3.Recovery
open Filter Set Function
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
local notation "A₂" => EuclideanSpace ℝ (Fin 2)

def knActualAngularAxis (i:Fin 2):A₂:=WithLp.toLp 2 (fun j=>if i=j then 1 else 0)
def knActualAngularPartial (f:A₂→ℝ) (x:A₂) (i:Fin 2):ℝ:=fderiv ℝ f x (knActualAngularAxis i)

theorem kn_actual_the_three_horizon_Killing_equations_annihilate_the_divergence_of_the_genuine_area_weighted_angular_shift
    (E F G ρ u v Eu Ev Fu Fv Gu Gv ux uy vx vy ρx ρy:ℝ)
    (pos:0<ρ) (det:ρ^2=E*G-F^2)
    (dx:2*ρ*ρx=Eu*G+E*Gu-2*F*Fu) (dy:2*ρ*ρy=Ev*G+E*Gv-2*F*Fv)
    (k0:u*Eu+v*Ev+2*(E*ux+F*vx)=0)
    (k1:u*Fu+v*Fv+F*ux+G*vx+E*uy+F*vy=0)
    (k2:u*Gu+v*Gv+2*(F*uy+G*vy)=0):
    ρx*u+ρ*ux+ρy*v+ρ*vy=0 := by
  have e:2*ρ*(ρx*u+ρ*ux+ρy*v+ρ*vy)=0:=by
    linear_combination G*k0-2*F*k1+E*k2+u*dx+v*dy+2*(ux+vy)*det
  exact (mul_eq_zero.mp e).resolve_left (mul_pos two_pos pos).ne'

theorem kn_actual_the_native_area_contraction_of_the_genuine_angular_Killing_field_is_closed_on_an_arbitrary_spacelike_horizon_two_chart
    (E F G u v:A₂→ℝ) (x:A₂) (Ed:DifferentiableAt ℝ E x) (Fd:DifferentiableAt ℝ F x)
    (Gd:DifferentiableAt ℝ G x) (ud:DifferentiableAt ℝ u x) (vd:DifferentiableAt ℝ v x):
    let D:=fun z=>E z*G z-F z*F z
    let ρ:=fun z=>Real.sqrt (D z)
    let d:=fun (f:A₂→ℝ) (i:Fin 2)=>knActualAngularPartial f x i
    0<D x →
    u x*d E 0+v x*d E 1+2*(E x*d u 0+F x*d v 0)=0 →
    u x*d F 0+v x*d F 1+F x*d u 0+G x*d v 0+E x*d u 1+F x*d v 1=0 →
    u x*d G 0+v x*d G 1+2*(F x*d u 1+G x*d v 1)=0 →
    d (fun z=>ρ z*u z) 0=d (fun z=> -(ρ z*v z)) 1 := by
  intro D ρ d det k0 k1 k2
  have DD:DifferentiableAt ℝ D x:=(Ed.mul Gd).sub (Fd.mul Fd)
  have rd:DifferentiableAt ℝ ρ x:=DD.sqrt det.ne'
  have sq:ρ x^2=E x*G x-F x^2:=by change Real.sqrt (D x)^2=_;rw [Real.sq_sqrt det.le];change E x*G x-F x*F x=_;ring
  have near:(fun z=>ρ z*ρ z)=ᶠ[𝓝 x] D:=(DD.continuousAt.eventually (Ioi_mem_nhds det)).mono (fun z hz=>Real.mul_self_sqrt hz.le)
  have prod (f g:A₂→ℝ) (fd:DifferentiableAt ℝ f x) (gd:DifferentiableAt ℝ g x) (i:Fin 2):
      d (fun z=>f z*g z) i=d f i*g x+f x*d g i:=by
    have fp:HasFDerivAt (fun z=>f z*g z) (f x • fderiv ℝ g x+g x • fderiv ℝ f x) x:=fd.hasFDerivAt.mul gd.hasFDerivAt
    change fderiv ℝ (fun z=>f z*g z) x (knActualAngularAxis i)=_
    rw [fp.fderiv]
    change f x*d g i+g x*d f i=_
    ring
  have de (i:Fin 2):2*ρ x*d ρ i=d E i*G x+E x*d G i-2*F x*d F i:=by
    have e:=congrArg (fun L:A₂→L[ℝ]ℝ=>L (knActualAngularAxis i)) near.fderiv_eq
    change d (fun z=>ρ z*ρ z) i=d D i at e
    have diff:HasFDerivAt D (fderiv ℝ (fun z=>E z*G z) x - fderiv ℝ (fun z=>F z*F z) x) x:=
      ((Ed.mul Gd).hasFDerivAt).sub ((Fd.mul Fd).hasFDerivAt)
    have val:d D i=d (fun z=>E z*G z) i-d (fun z=>F z*F z) i:=by
      change fderiv ℝ D x (knActualAngularAxis i)=_
      rw [diff.fderiv]
      rfl
    rw [val,prod ρ ρ rd rd,prod E G Ed Gd,prod F F Fd Fd] at e
    linarith only [e]
  have a:=kn_actual_the_three_horizon_Killing_equations_annihilate_the_divergence_of_the_genuine_area_weighted_angular_shift
    (E x) (F x) (G x) (ρ x) (u x) (v x) _ _ _ _ _ _ _ _ _ _ _ _ (Real.sqrt_pos.mpr det) sq (de 0) (de 1) k0 k1 k2
  have neg:d (fun z=> -(ρ z*v z)) 1= -d (fun z=>ρ z*v z) 1:=by
    change fderiv ℝ (fun z=> -(ρ z*v z)) x (knActualAngularAxis 1)=_
    rw [fderiv_fun_neg]
    rfl
  rw [neg,prod ρ u rd ud,prod ρ v rd vd]
  linarith only [a]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_native_area_contraction_of_the_genuine_angular_Killing_field_is_closed_on_an_arbitrary_spacelike_horizon_two_chart
