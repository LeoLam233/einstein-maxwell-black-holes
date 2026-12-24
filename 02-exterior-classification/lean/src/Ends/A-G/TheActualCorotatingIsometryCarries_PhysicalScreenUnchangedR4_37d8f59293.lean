import C30RSeatEndsTheActualThreeADMPotentialsHaveOneStationarySheetTraceInvariantUnderBothTheTrueStationaryMotionAndItsPhysicalCorotatingChargedDriftOnTheVerySameZeroGravityEnd
namespace EMClassification.C30RSeatEnds
open Set Function Topology Filter Tod3.ChartCovariance Tod3.StationaryRicci Tod4
open scoped Manifold Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "V₃" => (ℝ×(ℝ×ℝ))

def actualExtremeSharpCanonicalAngularWeight(s q a b ψ:ℝ):ℝ:=
 let l:=(1-s)/(1+s)
 let den:=1+l*q
 let u:=(1+q+a^2+b^2)/2
 let D:=(u+s*(1-u))^2+((s-1)*ψ/2)^2
 (D/den)^(-(2/3):ℝ)*D

/-- The field is the derivative of the same stationary action, including
when it vanishes identically or at a pole. There is no division by its norm
and no second choice of a circle action. -/
theorem the_actual_commuting_material_isometry_transports_the_stationary_generator_and_preserves_every_original_Ernst_factor_of_the_rank_one_deformed_screen
 {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
 (P:ℝ×C→C)(Φ:C×ℝ→C)(γ:(x:C)→TangentSpace PC x→TangentSpace PC x→ℝ)
 (ps:ContMDiff (RModel.prod PC) PC ∞ P)(fs:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)
 (p0:∀x,P (0,x)=x)(comm:∀s t x,Φ (P (s,x),t)=P (s,Φ (x,t)))
 (iso:∀t x u v,γ (Φ (x,t)) (mfderiv PC PC (fun z=>Φ (z,t)) x u) (mfderiv PC PC (fun z=>Φ (z,t)) x v)=γ x u v)
 (Γ:C→ℝ)(pot:C→V₃)(gInv:∀s x,Γ (Φ (x,s))=Γ x)(potInv:∀s x,pot (Φ (x,s))=pot x):
 let X:=fun x:C=>mfderiv RModel PC (fun s:ℝ=>P (s,x)) 0 (1:ℝ)
 let q:=fun x:C=>γ x (X x) (X x)
 let H:=fun s x=>actualExtremeSharpCanonicalAngularWeight s (q x) (pot x).1 (pot x).2.1 (pot x).2.2
 (∀t x,mfderiv PC PC (fun z=>Φ (z,t)) x (X x)=X (Φ (x,t))) ∧
 (∀t x,q (Φ (x,t))=q x) ∧ ∀s t x,
   let y:=Φ (x,t)
   H s y=H s x ∧ H s y*Γ y=H s x*Γ x ∧
   H s y/(1+((1-s)/(1+s))*q y)= H s x/(1+((1-s)/(1+s))*q x):=by
 intro X q H
 have cov(t:ℝ)(x:C):mfderiv PC PC (fun z=>Φ (z,t)) x (X x)=X (Φ (x,t)):=by
   let U:=fun s:ℝ=>P (s,x)
   let F:=fun z:C=>Φ (z,t)
   have us:ContMDiff RModel PC ∞ U:=ps.comp (contMDiff_id.prodMk contMDiff_const)
   have vs:ContMDiff PC PC ∞ F:=fs.comp (contMDiff_id.prodMk contMDiff_const)
   have eq:F∘U=fun s:ℝ=>P (s,Φ (x,t)):=funext (fun s=>comm s t x)
   have ch:=congrArg (fun f:ℝ→C=>mfderiv RModel PC f 0 (1:ℝ)) eq
   change mfderiv RModel PC (F∘U) 0 (1:ℝ)=X (Φ (x,t)) at ch
   have chain:=mfderiv_comp_apply (I:=RModel) (I':=PC) (I'':=PC) (g:=F) (f:=U) 0 (vs.mdifferentiableAt (by simp)) (us.mdifferentiableAt (by simp)) (1:ℝ)
   have out:=chain.symm.trans ch
   change mfderiv PC PC F (U 0) (X x)=X (Φ (x,t)) at out
   have eu:U 0=x:=p0 x
   let value:=fun a:C=>(mfderiv PC PC F a (show Ω from X x):Ω)
   exact (congrArg value eu.symm).trans out
 have sq(t:ℝ)(x:C):q (Φ (x,t))=q x:=by
   change γ (Φ (x,t)) (X (Φ (x,t))) (X (Φ (x,t)))=γ x (X x) (X x)
   rw [←cov]
   exact iso t x (X x) (X x)
 refine ⟨cov,sq,?_⟩
 intro s t x y
 have p:pot y=pot x:=potInv t x
 have n:q y=q x:=sq t x
 have h:H s y=H s x:=by dsimp only [H];rw [p,n]
 exact ⟨h,by rw [h,show Γ y=Γ x from gInv t x],by rw [h,n]⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_commuting_material_isometry_transports_the_stationary_generator_and_preserves_every_original_Ernst_factor_of_the_rank_one_deformed_screen
