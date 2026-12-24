import C30RSeatEndsTheDensityEquationOnTheActualChargedScreenDeterminesItsOwnGaussCurvatureAndRemovesEveryDerivativeOfCurvatureFromTheTraceFreeShearOfItsTrueMaterialDriftR3
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive EMClassification.Tod4 EMClassification.WedgeEdge EMClassification.Tod3.StationaryRicci
noncomputable section

/-- Differentiate a true quotient by multiplying through the actual smooth
nonzero denominator. This argument is independent of extensions off the
physical horizon other than for the scalar functions themselves. -/
private theorem nh_scalar_product
 (i:Fin 2)(x:SpaceTimeModel)(f g:SpaceTimeModel→ℝ)(df:DifferentiableAt ℝ f x)(dg:DifferentiableAt ℝ g x):
 originalNHNativeAngularDerivative i (fun z=>f z*g z) x=
 originalNHNativeAngularDerivative i f x*g x+f x*originalNHNativeAngularDerivative i g x:=by
 have d:=(df.hasFDerivAt.mul dg.hasFDerivAt).fderiv
 change fderiv ℝ (fun z=>f z*g z) x (eAxis (actualNHScreenIx i))=_
 rw [show fderiv ℝ (fun z=>f z*g z) x=_ from d]
 simp only [originalNHNativeAngularDerivative,chartPartial,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
 ring
set_option backward.isDefEq.respectTransparency false in
private theorem nh_diff_div {x:SpaceTimeModel}{f g:SpaceTimeModel→ℝ}
 (df:DifferentiableAt ℝ f x)(dg:DifferentiableAt ℝ g x)(nz:g x≠0):
 DifferentiableAt ℝ (fun z=>f z/g z) x:=by
 rw [show (fun z=>f z/g z)=f*g⁻¹ by funext z;exact div_eq_mul_inv _ _]
 exact df.mul (dg.inv nz)
private theorem nh_scalar_quotient
 (i:Fin 2)(x:SpaceTimeModel)(f g:SpaceTimeModel→ℝ)(df:DifferentiableAt ℝ f x)(dg:DifferentiableAt ℝ g x)(nz:g x≠0):
 originalNHNativeAngularDerivative i (fun z=>f z/g z) x=
 originalNHNativeAngularDerivative i f x/g x-f x*originalNHNativeAngularDerivative i g x/(g x)^2:=by
 let D:=originalNHNativeAngularDerivative i
 have loc:(fun z=>f z/g z*g z)=ᶠ[𝓝 x]f:=by
   filter_upwards [dg.continuousAt.eventually_ne nz] with z hz using div_mul_cancel₀ (f z) hz
 have same:D (fun z=>f z/g z*g z) x=D f x:=by unfold D originalNHNativeAngularDerivative chartPartial;rw [loc.fderiv_eq]
 have sub:=nh_scalar_product i x (fun z=>f z/g z) g (nh_diff_div df dg nz) dg
 change D (fun z=>f z/g z*g z) x=D (fun z=>f z/g z) x*g x+(f x/g x)*D g x at sub
 change D (fun z=>f z/g z) x=D f x/g x-f x*D g x/(g x)^2
 rw [same] at sub;field_simp [nz] at sub ⊢
 nlinarith only [sub]
private theorem nh_scalar_sub
 (i:Fin 2)(x:SpaceTimeModel)(f g:SpaceTimeModel→ℝ)(df:DifferentiableAt ℝ f x)(dg:DifferentiableAt ℝ g x):
 originalNHNativeAngularDerivative i (fun z=>f z-g z) x=originalNHNativeAngularDerivative i f x-originalNHNativeAngularDerivative i g x:=by
 have d:=(df.hasFDerivAt.sub dg.hasFDerivAt).fderiv
 change fderiv ℝ (fun z=>f z-g z) x (eAxis (actualNHScreenIx i))=_
 rw [show fderiv ℝ (fun z=>f z-g z) x=_ from d];rfl
private theorem nh_scalar_const(i:Fin 2)(x:SpaceTimeModel)(c:ℝ):
 originalNHNativeAngularDerivative i (fun _=>c) x=0:=by simp [originalNHNativeAngularDerivative,chartPartial]
theorem the_three_literal_scalar_terms_in_the_actual_degenerate_end_shear_have_their_angular_differentials_from_the_same_density_laplacian_and_two_norms
 (x:SpaceTimeModel)(Γ Δ a p:SpaceTimeModel→ℝ)(g:DifferentiableAt ℝ Γ x)(dz:DifferentiableAt ℝ Δ x)
 (da:DifferentiableAt ℝ a x)(dp:DifferentiableAt ℝ p x)(pos:0<Γ x)(i:Fin 2):
 let D:=originalNHNativeAngularDerivative i
 D (fun z=>1/(2*Γ z)) x= -D Γ x/(2*(Γ x)^2) ∧
 D (fun z=> -Δ z/2+(p z-a z)/(4*Γ z)) x=
    -D Δ x/2+(D p x-D a x)/(4*Γ x)-(p x-a x)*D Γ x/(4*(Γ x)^2) ∧
 D (fun z=>(Δ z-a z/Γ z)/2) x=(D Δ x-D a x/Γ x+a x*D Γ x/(Γ x)^2)/2:=by
 intro D
 have cd(c:ℝ):DifferentiableAt ℝ (fun _:SpaceTimeModel=>c) x:=differentiableAt_const c
 have mult(c:ℝ):originalNHNativeAngularDerivative i (fun z=>c*Γ z) x=c*D Γ x:=by
   rw [show originalNHNativeAngularDerivative i (fun z=>c*Γ z) x=_ from nh_scalar_product i x (fun _=>c) Γ (cd _) g,nh_scalar_const];ring
 constructor
 · rw [show D (fun z=>1/(2*Γ z)) x=_ from nh_scalar_quotient i x (fun _=>1) (fun z=>2*Γ z) (cd _) ((cd _).mul g) (by positivity),nh_scalar_const,mult];field_simp [pos.ne'] <;> ring
 constructor
 · let f:=fun z=> -Δ z/2
   let k:=fun z=>(p z-a z)/(4*Γ z)
   have fd:DifferentiableAt ℝ f x:=nh_diff_div (f:=fun z=> -Δ z) (g:=fun _=>(2:ℝ)) dz.neg (cd 2) (by norm_num)
   have kd:DifferentiableAt ℝ k x:=nh_diff_div (f:=fun z=>p z-a z) (g:=fun z=>4*Γ z) (dp.sub da) ((cd 4).mul g) (by positivity)
   have df:D f x= -D Δ x/2:=by
     have neg:D (fun z=> -Δ z) x= -D Δ x:=by
       change fderiv ℝ (fun z=> -Δ z) x _=_
       rw [show fderiv ℝ (fun z=> -Δ z) x=_ from dz.hasFDerivAt.neg.fderiv];rfl
     have aux:=nh_scalar_quotient i x (fun z=> -Δ z) (fun _=>2) dz.neg (cd 2) (by norm_num)
     change D f x=D (fun z=> -Δ z) x/2-(-Δ x)*D (fun _=>2) x/(2:ℝ)^2 at aux
     rw [aux,neg,show D (fun _=>2) x=0 from nh_scalar_const i x 2];ring
   have dk:D k x=(D p x-D a x)/(4*Γ x)-(p x-a x)*D Γ x/(4*(Γ x)^2):=by
     rw [show D k x=_ from nh_scalar_quotient i x (fun z=>p z-a z) (fun z=>4*Γ z) (dp.sub da) ((cd _).mul g) (by positivity),nh_scalar_sub i x p a dp da,mult]
     field_simp [pos.ne'] <;> ring
   have both:D (fun z=>f z+k z) x=D f x+D k x:=by
     change fderiv ℝ (fun z=>f z+k z) x _=_
     rw [show fderiv ℝ (fun z=>f z+k z) x=_ from (fd.hasFDerivAt.add kd.hasFDerivAt).fderiv];rfl
   rw [show D (fun z=> -Δ z/2+(p z-a z)/(4*Γ z)) x=_ from both,df,dk];ring
 · let h:=fun z=>Δ z-a z/Γ z
   have hd:DifferentiableAt ℝ h x:=dz.sub (nh_diff_div da g pos.ne')
   have eq:D h x=D Δ x-(D a x/Γ x-a x*D Γ x/(Γ x)^2):=by
     rw [show D h x=_ from nh_scalar_sub i x Δ (fun z=>a z/Γ z) dz (nh_diff_div da g pos.ne'),nh_scalar_quotient i x a Γ da g pos.ne']
   have last:=nh_scalar_quotient i x h (fun _=>2) hd (cd _) (by norm_num)
   change D (fun z=>h z/2) x=D h x/2-h x*D (fun _=>2) x/(2:ℝ)^2 at last
   change D (fun z=>h z/2) x=_
   rw [last,eq,show D (fun _=>2) x=0 from nh_scalar_const i x 2];ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_three_literal_scalar_terms_in_the_actual_degenerate_end_shear_have_their_angular_differentials_from_the_same_density_laplacian_and_two_norms
