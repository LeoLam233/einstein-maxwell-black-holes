import C30RSeatEndsTheActualClosedRotationRowAndEachParallelScreenRowHaveSmoothScalarPrimitivesInTheirOwnOriginalConvexAngularCoordinates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
local notation "Y" => (ℝ×ℝ)
local notation "α" => (Y→L[ℝ]ℝ)
def nativePhysicalAngularColumn(i:Fin 2):Y:=if i=0 then (1,0) else (0,1)
def nativePhysicalAngularForm(u v:ℝ):α:=u • ContinuousLinearMap.fst ℝ ℝ ℝ+v • ContinuousLinearMap.snd ℝ ℝ ℝ
def nativePhysicalAngularPartial(i:Fin 2)(f:Y→ℝ)(y:Y):ℝ:=fderiv ℝ f y (nativePhysicalAngularColumn i)
local notation "D" => nativePhysicalAngularPartial
private theorem val (u v:ℝ)(z:Y):nativePhysicalAngularForm u v z=u*z.1+v*z.2:=rfl
private theorem primitive (U:Set Y)(op:IsOpen U)(conv:Convex ℝ U)(u v:Y→ℝ)
 (hu:ContDiffOn ℝ ∞ u U)(hv:ContDiffOn ℝ ∞ v U)(cross:∀y∈U,D 0 v y=D 1 u y):
 ∃f:Y→ℝ,ContDiffOn ℝ ∞ f U ∧ ∀y∈U,HasFDerivAt f (nativePhysicalAngularForm (u y) (v y)) y:=by
 let w:=fun y=>nativePhysicalAngularForm (u y) (v y)
 have ws:ContDiffOn ℝ ∞ w U:=(hu.smul contDiffOn_const).add (hv.smul contDiffOn_const)
 have x:(fun z=>w z (1,0))=u:=by funext z;simp [w,val]
 have y:(fun z=>w z (0,1))=v:=by funext z;simp [w,val]
 apply one_closed_smooth_covector_row_has_a_single_smooth_primitive_throughout_its_original_open_convex_angular_room U op conv w ws
 rw [x,y];exact cross

/-- Integrating the actual rotation and then the two parallel one-forms on a
single convex room constructs a writer whose derivative exactly measures the
original metric on arbitrary pairs of tangent vectors. -/
theorem the_closed_rotation_form_and_the_two_true_angular_structure_equations_integrate_to_one_smooth_Euclidean_writer_of_the_original_metric
 (U:Set Y)(op:IsOpen U)(conv:Convex ℝ U)(e f om:Fin 2→Y→ℝ)
 (es:∀k,ContDiffOn ℝ ∞ (e k) U)(fs:∀k,ContDiffOn ℝ ∞ (f k) U)(os:∀k,ContDiffOn ℝ ∞ (om k) U)
 (zero:∀y∈U,D 0 (om 1) y=D 1 (om 0) y)
 (se:∀y∈U,D 0 (e 1) y-D 1 (e 0) y= -(om 0 y)*f 1 y+om 1 y*f 0 y)
 (sf:∀y∈U,D 0 (f 1) y-D 1 (f 0) y=om 0 y*e 1 y-om 1 y*e 0 y):
 ∃X:Y→Y,ContDiffOn ℝ ∞ X U ∧ ∀y∈U,∀u v:Y,
   let J:=fderiv ℝ X y;let a:=nativePhysicalAngularForm (e 0 y) (e 1 y);let b:=nativePhysicalAngularForm (f 0 y) (f 1 y)
   (J u).1*(J v).1+(J u).2*(J v).2=a u*a v+b u*b v:=by
 obtain ⟨t,ts,dt⟩:=primitive U op conv (om 0) (om 1) (os 0) (os 1) zero
 let a:=fun k (y:Y)=>Real.cos (t y)*e k y+Real.sin (t y)*f k y
 let b:=fun k (y:Y)=> -Real.sin (t y)*e k y+Real.cos (t y)*f k y
 have sa(k:Fin 2):ContDiffOn ℝ ∞ (a k) U:=(ts.cos.mul (es k)).add (ts.sin.mul (fs k))
 have sb(k:Fin 2):ContDiffOn ℝ ∞ (b k) U:=(ts.sin.neg.mul (es k)).add (ts.cos.mul (fs k))
 have closed(y:Y)(hy:y∈U):D 0 (a 1) y=D 1 (a 0) y ∧ D 0 (b 1) y=D 1 (b 0) y:=by
   let h:=nativePhysicalAngularForm (om 0 y) (om 1 y)
   have hh(i:Fin 2):h (nativePhysicalAngularColumn i)=om i y:=by fin_cases i <;>simp [h,nativePhysicalAngularColumn,val]
   have ev(k:Fin 2):DifferentiableAt ℝ (e k) y:=((es k).contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
   have fv(k:Fin 2):DifferentiableAt ℝ (f k) y:=((fs k).contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
   have da(i k:Fin 2):D i (a k) y= -Real.sin (t y)*om i y*e k y+Real.cos (t y)*D i (e k) y+Real.cos (t y)*om i y*f k y+Real.sin (t y)*D i (f k) y:=by
     have dd:=(((dt y hy).cos.mul (ev k).hasFDerivAt).add ((dt y hy).sin.mul (fv k).hasFDerivAt)).fderiv
     change fderiv ℝ (fun z=>Real.cos (t z)*e k z+Real.sin (t z)*f k z) y (nativePhysicalAngularColumn i)=_
     rw [show fderiv ℝ (fun z=>Real.cos (t z)*e k z+Real.sin (t z)*f k z) y=_ from dd];simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
     simp only [nativePhysicalAngularPartial,show nativePhysicalAngularForm (om 0 y) (om 1 y)=h from rfl,hh,Pi.neg_apply];ring
   have db(i k:Fin 2):D i (b k) y= -Real.cos (t y)*om i y*e k y-Real.sin (t y)*D i (e k) y-Real.sin (t y)*om i y*f k y+Real.cos (t y)*D i (f k) y:=by
     have dd:=(((dt y hy).sin.neg.mul (ev k).hasFDerivAt).add ((dt y hy).cos.mul (fv k).hasFDerivAt)).fderiv
     change fderiv ℝ (fun z=> -Real.sin (t z)*e k z+Real.cos (t z)*f k z) y (nativePhysicalAngularColumn i)=_
     rw [show fderiv ℝ (fun z=> -Real.sin (t z)*e k z+Real.cos (t z)*f k z) y=_ from dd];simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,smul_eq_mul]
     simp only [nativePhysicalAngularPartial,show nativePhysicalAngularForm (om 0 y) (om 1 y)=h from rfl,hh,Pi.neg_apply];ring
   constructor
   · rw [da,da];linear_combination Real.cos (t y)*(se y hy)+Real.sin (t y)*(sf y hy)
   · rw [db,db];linear_combination -Real.sin (t y)*(se y hy)+Real.cos (t y)*(sf y hy)
 obtain ⟨x,xs,dx⟩:=primitive U op conv (a 0) (a 1) (sa 0) (sa 1) (fun y hy=>(closed y hy).1)
 obtain ⟨z,zs,dz⟩:=primitive U op conv (b 0) (b 1) (sb 0) (sb 1) (fun y hy=>(closed y hy).2)
 refine ⟨fun u=>(x u,z u),xs.prodMk zs,?_⟩
 intro y hy u v J E F
 have jac:=((dx y hy).prodMk (dz y hy)).fderiv
 change (fderiv ℝ (fun u=>(x u,z u)) y u).1*(fderiv ℝ (fun u=>(x u,z u)) y v).1+(fderiv ℝ (fun u=>(x u,z u)) y u).2*(fderiv ℝ (fun u=>(x u,z u)) y v).2=_
 rw [jac]
 change (nativePhysicalAngularForm (a 0 y) (a 1 y) u)*(nativePhysicalAngularForm (a 0 y) (a 1 y) v)+(nativePhysicalAngularForm (b 0 y) (b 1 y) u)*(nativePhysicalAngularForm (b 0 y) (b 1 y) v)=_
 dsimp only [a,b,E,F];simp only [val]
 linear_combination (e 0 y*u.1+e 1 y*u.2)*(e 0 y*v.1+e 1 y*v.2)*(Real.sin_sq_add_cos_sq (t y))+(f 0 y*u.1+f 1 y*u.2)*(f 0 y*v.1+f 1 y*v.2)*(Real.sin_sq_add_cos_sq (t y))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_closed_rotation_form_and_the_two_true_angular_structure_equations_integrate_to_one_smooth_Euclidean_writer_of_the_original_metric
