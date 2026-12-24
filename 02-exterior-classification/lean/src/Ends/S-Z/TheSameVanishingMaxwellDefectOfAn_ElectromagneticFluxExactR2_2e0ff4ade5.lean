import C30RSeatEndsTheWeightedMaxwellPotentialsOfTheActualDegenerateAngularScreenPayTheirOwnExactFluxAndItsPhysicalNonnegativeEnergyAtTheOriginalHorizonR2
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive EMClassification.Tod4 EMClassification.WedgeEdge EMClassification.Tod3.StationaryRicci
noncomputable section

private theorem derivativeProduct
 (i:Fin 2)(x:SpaceTimeModel)(f g:SpaceTimeModel→ℝ)(df:DifferentiableAt ℝ f x)(dg:DifferentiableAt ℝ g x):
 originalNHNativeAngularDerivative i (fun z=>f z*g z) x=
 originalNHNativeAngularDerivative i f x*g x+f x*originalNHNativeAngularDerivative i g x:=by
 have d:=(df.hasFDerivAt.mul dg.hasFDerivAt).fderiv
 change fderiv ℝ (fun z=>f z*g z) x (eAxis (actualNHScreenIx i))=_
 rw [show fderiv ℝ (fun z=>f z*g z) x=_ from d]
 simp only [originalNHNativeAngularDerivative,chartPartial,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
 ring

/-- These are two scalars in the original Gaussian chart; the sign of the
magnetic scalar need never be chosen across two charts. The curl current in
the actual earlier positive-divergence argument becomes d(UV), on the same
zero slice and without dividing by either physical charge. -/
theorem the_zero_original_Maxwell_defect_makes_the_weighted_charge_stationary_and_the_real_electromagnetic_current_the_derivative_of_its_two_weighted_potentials
 {O:Set SpaceTimeModel}(g:ActualSmoothNHWrittenData O)(op:IsOpen O)
 (Γ:SpaceTimeModel→ℝ)(gs:ContDiffOn ℝ ∞ Γ O)(x:SpaceTimeModel)(hx:x∈O)
 (ax:axisRead 1 x=0)(gp:0<Γ x)
 (einstein:∀i j,ricci g.metric x i j=2*emStress g.metric g.field x i j)
 (maxwell:∀i j k,exteriorDerivative (hodgeTwo g.metric g.field) x i j k=0):
 let D:=originalNHNativeAngularDerivative
 let ρ:=actualNHScreenDensity g.a g.b g.c
 let β:=actualNHScreenPhysicalMagnetism g.a g.b g.c g.ζ
 let P:=actualNHScreenElectromagneticPotential g.ψ g.a g.b g.c g.ζ
 let U:=fun z=>Γ z*g.ψ z;let V:=fun z=>Γ z*β z
 let W:=fun (i:Fin 2) z=>D i Γ z+Γ z*actualNHScreenOneForm g.h₁ g.h₂ i z
 let v:=originalNHNativeRaised g W
 let EA:=originalMaterialScreenStarLinear g.a g.b g.c x ((Γ x)⁻¹ • (fun i=>W i x))
 let defect:Fin 2→ℝ:=(fun i=>D i V x)-U x • EA
 (∀i,defect i=0)→
 (∀i,D i U x= -(V x)*EA i ∧ D i V x=U x*EA i) ∧
 (∀i,D i (fun z=>U z*U z+V z*V z) x=0) ∧
 (∑i:Fin 2,v i x*D i U x)=0 ∧ (∑i:Fin 2,v i x*D i V x)=0 ∧
 (2*U x*D 1 V x-(Γ x*P x)*(ρ x*v 0 x))=D 1 (fun z=>U z*V z) x ∧
 (2*U x*D 0 V x+(Γ x*P x)*(ρ x*v 1 x))=D 0 (fun z=>U z*V z) x:=by
 intro D ρ β P U V W v EA defect zero
 let w:Fin 2→ℝ:=fun i=>W i x
 let E:=originalMaterialScreenStarLinear g.a g.b g.c x
 have hxU:DifferentiableAt ℝ U x:=((gs.mul g.ψC).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have hxV:DifferentiableAt ℝ V x:=((gs.mul g.screen_magnetic_scalar_smooth).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have z:defect=0:=funext zero
 have r:= (the_true_charged_horizon_maxwell_equation_identifies_the_differential_of_its_own_weighted_potentials_and_the_whole_error_energy_with_the_original_angular_two_form g op x hx ax einstein maxwell Γ gs gp).1
 change E defect=(fun i=>D i U x)+V x • EA at r
 rw [z,map_zero] at r
 have rows(i:Fin 2):D i U x= -(V x)*EA i ∧ D i V x=U x*EA i:=by
   have a:=congrFun r i; change 0=D i U x+V x*EA i at a
   have b:=zero i;change D i V x-U x*EA i=0 at b
   constructor <;> linarith
 have q(i:Fin 2):D i (fun z=>U z*U z+V z*V z) x=0:=by
   have add:=((hxU.mul hxU).hasFDerivAt.add (hxV.mul hxV).hasFDerivAt).fderiv
   change fderiv ℝ (fun z=>U z*U z+V z*V z) x (eAxis (actualNHScreenIx i))=0
   rw [show fderiv ℝ (fun z=>U z*U z+V z*V z) x=_ from add]
   change D i (fun z=>U z*U z) x+D i (fun z=>V z*V z) x=0
   rw [show D i (fun z=>U z*U z) x=_ from derivativeProduct i x U U hxU hxU,
     show D i (fun z=>V z*V z) x=_ from derivativeProduct i x V V hxV hxV]
   change D i U x*U x+U x*D i U x+(D i V x*V x+V x*D i V x)=0
   rw [(rows i).1,(rows i).2];ring
 have star:=the_star_of_the_genuine_positive_angular_metric_squares_to_minus_identity_and_its_wedge_with_the_original_one_form_is_minus_the_true_norm_times_the_actual_area g.a g.b g.c x (g.positive x hx)
 let H:=actualNHScreenInverse g.a g.b g.c x
 have sym:H 0 1=H 1 0:=rfl
 have e0:EA 0=-(ρ x*(Γ x)⁻¹)*v 1 x:=by
   have e:=star.2 ((Γ x)⁻¹ • w) (![0,1]:Fin 2→ℝ)
   change EA 0*1-EA 1*0= -ρ x*(∑a:Fin 2,∑b:Fin 2,H a b*(((Γ x)⁻¹ • w) a)*(![0,1]:Fin 2→ℝ) b) at e
   simp only [Fin.sum_univ_two, Matrix.cons_val_zero,Matrix.cons_val_one,Pi.smul_apply,smul_eq_mul,mul_one,mul_zero,zero_add,add_zero,sub_zero] at e
   rw [e]
   change _= -(ρ x*(Γ x)⁻¹)*(∑j:Fin 2,H 1 j*w j)
   rw [Fin.sum_univ_two,sym];ring
 have e1:EA 1=(ρ x*(Γ x)⁻¹)*v 0 x:=by
   have e:=star.2 ((Γ x)⁻¹ • w) (![1,0]:Fin 2→ℝ)
   change EA 0*0-EA 1*1= -ρ x*(∑a:Fin 2,∑b:Fin 2,H a b*(((Γ x)⁻¹ • w) a)*(![1,0]:Fin 2→ℝ) b) at e
   simp only [Fin.sum_univ_two, Matrix.cons_val_zero,Matrix.cons_val_one,Pi.smul_apply,smul_eq_mul,mul_one,mul_zero,zero_add,add_zero,zero_sub] at e
   change EA 1=(ρ x*(Γ x)⁻¹)*(∑j:Fin 2,H 0 j*w j)
   rw [Fin.sum_univ_two,sym];linear_combination -e
 have charge: U x*U x+V x*V x=(Γ x*P x)*Γ x:=by
   change (Γ x*g.ψ x)*(Γ x*g.ψ x)+(Γ x*β x)*(Γ x*β x)=(Γ x*((g.ψ x)^2+(β x)^2))*Γ x
   ring
 refine ⟨rows,q,?_,?_,?_,?_⟩
 · rw [Fin.sum_univ_two,(rows 0).1,(rows 1).1,e0,e1];ring
 · rw [Fin.sum_univ_two,(rows 0).2,(rows 1).2,e0,e1];ring
 · rw [show D 1 (fun z=>U z*V z) x=_ from derivativeProduct 1 x U V hxU hxV]
   change 2*U x*D 1 V x-(Γ x*P x)*(ρ x*v 0 x)=D 1 U x*V x+U x*D 1 V x
   rw [(rows 1).1,(rows 1).2,e1]
   field_simp [gp.ne'];linear_combination (ρ x*v 0 x)*charge
 · rw [show D 0 (fun z=>U z*V z) x=_ from derivativeProduct 0 x U V hxU hxV]
   change 2*U x*D 0 V x+(Γ x*P x)*(ρ x*v 1 x)=D 0 U x*V x+U x*D 0 V x
   rw [(rows 0).1,(rows 0).2,e0]
   field_simp [gp.ne'];linear_combination -(ρ x*v 1 x)*charge
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_zero_original_Maxwell_defect_makes_the_weighted_charge_stationary_and_the_real_electromagnetic_current_the_derivative_of_its_two_weighted_potentials
