import C30RSeatEndsTheActualCorotatingIsometryCarriesTheGenuineStationaryAngularGeneratorAndLeavesEveryErnstCoefficientOfItsTransformedPhysicalScreenUnchangedR4
import C30RSeatEndsTheActualThreeCanonicalPotentialTracesAndTheSamePhysicalAngularScreenProduceTheSmoothPositiveParameterizedInnerCapAndReturnTheUnchangedCapAtOneR3
namespace EMClassification.C30RSeatEnds
open Function Topology Filter Tod4
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "V₃" => (ℝ×(ℝ×ℝ))
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]

/-- The stationary motion, including at a zero of its speed, transports
the actual corotating generator and is an isometry of every one of the
installed Ernst cap screens. The parameter weights use the same terminal
three-potential trace. No estimates on derivatives of a long angular
trajectory in a single chart enter the proof. -/
theorem the_stationary_motion_of_the_original_charged_angular_room_has_its_true_corotating_vector_and_its_entire_canonical_parameter_family_of_screen_isometries
 (P:StationaryFlow C)(flow:ContMDiff (RModel.prod PC) PC ∞ (fun w:ℝ×C=>P.eval w.1 w.2))
 (Φ:ℝ×C→C)(smoothW:ContMDiff (RModel.prod PC) PC ∞ Φ)(W₀:∀x,Φ (0,x)=x)
 (comm:∀t u x,P.eval t (Φ (u,x))=Φ (u,P.eval t x))(σ:ℝ)
 (γ:(x:C)→TangentSpace PC x→TangentSpace PC x→ℝ)(Γ:C→ℝ)(tr:C→V₃)
 (iso:∀t x u v,γ (P.eval t x) (mfderiv PC PC (P.eval t) x u) (mfderiv PC PC (P.eval t) x v)=γ x u v)
 (gi:∀t x,Γ (P.eval t x)=Γ x)(ti:∀t x,tr (P.eval t x)=tr x):
 let Y:=fun x:C=>mfderiv RModel PC (fun t:ℝ=>P.eval (σ*t) x) 0 (1:ℝ)
 let W:=fun x:C=>mfderiv RModel PC (fun t:ℝ=>Φ (t,x)) 0 (1:ℝ)
 let q:=fun x:C=>γ x (Y x) (Y x)
 let H:=fun s x=>actualAngularCapCanonicalFactor s (q x) (tr x).1 (tr x).2.1 (tr x).2.2
 let Γs:=fun s x=>H s x*Γ x
 let G:=fun (s:ℝ)(x:C)(v w:TangentSpace PC x)=>
   let l:=actualAngularCapJitter s
   H s x*(γ x v w-l*(2+l*q x)/(1+l*q x)^2*γ x (Y x) v*γ x (Y x) w)
 (∀t x,mfderiv PC PC (P.eval t) x (W x)=W (P.eval t x)) ∧
 (∀t x,mfderiv PC PC (P.eval t) x (Y x)=Y (P.eval t x)) ∧
 ∀s t x,Γs s (P.eval t x)=Γs s x ∧ ∀v w,
   G s (P.eval t x) (mfderiv PC PC (P.eval t) x v) (mfderiv PC PC (P.eval t) x w)=G s x v w:=by
 intro Y W q H Γs G
 let F:=fun z:C×ℝ=>P.eval z.2 z.1
 have fs:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ F:=
   flow.comp (contMDiff_snd.prodMk contMDiff_fst)
 let P':=fun z:ℝ×C=>P.eval (σ*z.1) z.2
 have ps:ContMDiff (RModel.prod PC) PC ∞ P':=
   flow.comp ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd)
 have cp(t u:ℝ)(x:C):F (P' (t,x),u)=P' (t,F (x,u)):=by
   change P.eval u (P.eval (σ*t) x)=P.eval (σ*t) (P.eval u x)
   rw [←P.add,←P.add,add_comm u (σ*t)]
 have yc:=the_actual_commuting_material_isometry_transports_the_stationary_generator_and_preserves_every_original_Ernst_factor_of_the_rank_one_deformed_screen
    P' F γ ps fs (fun x=>by simp only [P',mul_zero,P.zero]) cp iso Γ tr gi ti
 have wy:=the_actual_commuting_material_isometry_transports_the_stationary_generator_and_preserves_every_original_Ernst_factor_of_the_rank_one_deformed_screen
    Φ F γ smoothW fs W₀ (fun u t x=>comm t u x) iso Γ tr gi ti
 have yc'(t:ℝ)(x:C):mfderiv PC PC (P.eval t) x (Y x)=Y (P.eval t x):=yc.1 t x
 refine ⟨wy.1,yc',?_⟩
 intro s t x
 let y:=P.eval t x
 have qq:q y=q x:=yc.2.1 t x
 have price:H s y=H s x:=by dsimp only [H];rw [qq,show tr y=tr x from ti t x]
 refine ⟨by change H s y*Γ y=H s x*Γ x; rw [price,show Γ y=Γ x from gi t x],?_⟩
 intro v w
 have row(u:TangentSpace PC x):γ y (Y y) (mfderiv PC PC (P.eval t) x u)=γ x (Y x) u:=by
   rw [←yc' t x]; exact iso t x (Y x) u
 change H s y*(_-_*(_+_*q y)/(1+_*q y)^2*_ *_)=H s x*_
 rw [qq,price,iso t x v w,row v,row w]

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_stationary_motion_of_the_original_charged_angular_room_has_its_true_corotating_vector_and_its_entire_canonical_parameter_family_of_screen_isometries
