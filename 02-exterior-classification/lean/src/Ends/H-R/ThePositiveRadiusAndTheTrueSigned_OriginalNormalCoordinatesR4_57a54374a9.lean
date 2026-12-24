import C30RSeatEndsTheNamedCorrectedPhysicalWriterOfEachSignedGaussianArmRetainsItsOwnSmoothSpacetimeInverseThroughoutItsActualPositiveQuadrantR3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
local notation "Ω" => (ℝ×ℝ)
local notation "I" => 𝓘(ℝ,Ω)
local notation "R₂" => (ModelWithCorners.prod I I)
local notation "R₃" => (RModel.prod (RModel.prod I))
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I ∞ C]

/-- The target is the whole positive quadrant; this change of measured
coordinates does not prescribe a bounded logarithm or write through
the r=0 face.  The original angle is unchanged in both directions. -/
theorem the_actual_positive_material_radius_time_and_smooth_angular_normalization_have_one_smooth_inverse_which_reads_the_identical_angle_on_the_full_positive_quadrant
 (κ:ℝ)(kp:0<κ)(w:C→ℝ)(ws:ContMDiff I RModel ∞ w):
 let X:=fun z:ℝ×ℝ×C=>((z.1*Real.exp (κ*z.2.1+w z.2.2),z.1*Real.exp (-(κ*z.2.1+w z.2.2))),z.2.2)
 ∃B:OpenPartialHomeomorph (ℝ×ℝ×C) (Ω×C),
   B.source={z|0<z.1} ∧ B.target={z|0<z.1.1 ∧ 0<z.1.2} ∧
   (∀z,B z=X z) ∧ (∀u,(B.symm u).2.2=u.2) ∧ ContMDiff R₃ R₂ ∞ X ∧
   ∀u∈B.target,ContMDiffAt R₂ R₃ ∞ B.symm u:=by
 classical
 intro X
 let α:=fun z:ℝ×ℝ×C=>κ*z.2.1+w z.2.2
 let ν:=fun z:Ω×C=>Real.exp ((Real.log z.1.1+Real.log z.1.2)/2)
 let θ:=fun z:Ω×C=>((Real.log z.1.1-Real.log z.1.2)/2-w z.2)/κ
 let Y:=fun z:Ω×C=>(ν z,θ z,z.2)
 let U:Set (ℝ×ℝ×C):={z|0<z.1}
 let V:Set (Ω×C):={z|0<z.1.1 ∧ 0<z.1.2}
 have ρ:ContMDiff R₃ RModel ∞ (Prod.fst:ℝ×ℝ×C→ℝ):=contMDiff_fst
 have t:ContMDiff R₃ RModel ∞ (fun z:ℝ×ℝ×C=>z.2.1):=contMDiff_fst.comp contMDiff_snd
 have y:ContMDiff R₃ I ∞ (fun z:ℝ×ℝ×C=>z.2.2):=contMDiff_snd.comp contMDiff_snd
 have a:ContMDiff R₃ RModel ∞ α:=(contMDiff_const.mul t).add (ws.comp y)
 have A₁:=ρ.mul (Real.contDiff_exp.contMDiff.comp a)
 have A₂:=ρ.mul (Real.contDiff_exp.contMDiff.comp a.neg)
 have vec:ContMDiff R₃ I ∞ (fun z:ℝ×ℝ×C=>(z.1*Real.exp (α z),z.1*Real.exp (-α z))):=fun z=>(contMDiffAt_prod_module_iff _).2 ⟨A₁ z,A₂ z⟩
 have fwd:ContMDiff R₃ R₂ ∞ X:=vec.prodMk y
 have pa:ContMDiff R₂ RModel ∞ (fun z:Ω×C=>z.1.1):=(contMDiff_iff_contDiff.mpr (contDiff_fst:ContDiff ℝ ∞ (Prod.fst:Ω→ℝ))).comp contMDiff_fst
 have pb:ContMDiff R₂ RModel ∞ (fun z:Ω×C=>z.1.2):=(contMDiff_iff_contDiff.mpr (contDiff_snd:ContDiff ℝ ∞ (Prod.snd:Ω→ℝ))).comp contMDiff_fst
 have back(u:Ω×C)(uv:u∈V):ContMDiffAt R₂ R₃ ∞ Y u:=by
   have los(z:ℝ)(nz:z≠0):ContMDiffAt RModel RModel ∞ Real.log z:=(Real.contDiffAt_log.mpr nz).contMDiffAt
   have la:ContMDiffAt R₂ RModel ∞ (fun z:Ω×C=>Real.log z.1.1) u:=(los u.1.1 uv.1.ne').comp u (pa u)
   have lb:ContMDiffAt R₂ RModel ∞ (fun z:Ω×C=>Real.log z.1.2) u:=(los u.1.2 uv.2.ne').comp u (pb u)
   have sp:ContMDiffAt R₂ RModel ∞ (fun z:Ω×C=>(Real.log z.1.1+Real.log z.1.2)/2) u:=by
      apply ((la.add lb).mul (contMDiffAt_const (c:=((2:ℝ)⁻¹)))).congr_of_eventuallyEq
      exact Eventually.of_forall (fun z=>show (Real.log z.1.1+Real.log z.1.2)/(2:ℝ)=(Real.log z.1.1+Real.log z.1.2)*(2:ℝ)⁻¹ from div_eq_mul_inv _ _)
   have sm:ContMDiffAt R₂ RModel ∞ (fun z:Ω×C=>(Real.log z.1.1-Real.log z.1.2)/2) u:=by
      apply ((la.sub lb).mul (contMDiffAt_const (c:=((2:ℝ)⁻¹)))).congr_of_eventuallyEq
      exact Eventually.of_forall (fun z=>show (Real.log z.1.1-Real.log z.1.2)/(2:ℝ)=(Real.log z.1.1-Real.log z.1.2)*(2:ℝ)⁻¹ from div_eq_mul_inv _ _)
   have wj:ContMDiffAt R₂ RModel ∞ (fun z:Ω×C=>w z.2) u:=((ws.comp contMDiff_snd) u)
   have nr:ContMDiffAt R₂ RModel ∞ ν u:=Real.contDiff_exp.contMDiff.contMDiffAt.comp u sp
   have trav:ContMDiffAt R₂ RModel ∞ θ u:=by
      apply ((sm.sub wj).mul (contMDiffAt_const (c:=κ⁻¹))).congr_of_eventuallyEq
      exact Eventually.of_forall (fun z=>show ((Real.log z.1.1-Real.log z.1.2)/2-w z.2)/κ=((Real.log z.1.1-Real.log z.1.2)/2-w z.2)*κ⁻¹ from div_eq_mul_inv _ _)
   exact nr.prodMk (trav.prodMk contMDiffAt_snd)
 have xpos(z:ℝ×ℝ×C)(zu:z∈U):X z∈V:=⟨mul_pos zu (Real.exp_pos _),mul_pos zu (Real.exp_pos _)⟩
 have inv₁(z:ℝ×ℝ×C)(zu:z∈U):Y (X z)=z:=by
   have xr:z.1≠0:=(show 0<z.1 from zu).ne'
   have l₁:Real.log ((X z).1.1)=Real.log z.1+α z:=by rw [show (X z).1.1=z.1*Real.exp (α z) from rfl,Real.log_mul xr (Real.exp_pos _).ne',Real.log_exp]
   have l₂:Real.log ((X z).1.2)=Real.log z.1+(-α z):=by rw [show (X z).1.2=z.1*Real.exp (-α z) from rfl,Real.log_mul xr (Real.exp_pos _).ne',Real.log_exp]
   refine Prod.ext ?_ (Prod.ext ?_ rfl)
   · change Real.exp ((Real.log ((X z).1.1)+Real.log ((X z).1.2))/2)=z.1
     rw [l₁,l₂];convert Real.exp_log (show 0<z.1 from zu) using 2 <;> ring
   · change ((Real.log ((X z).1.1)-Real.log ((X z).1.2))/2-w z.2.2)/κ=z.2.1
     rw [l₁,l₂];dsimp only [α];field_simp;ring
 have inv₂(z:Ω×C)(zv:z∈V):X (Y z)=z:=by
   have cancel:κ*θ z+w z.2=(Real.log z.1.1-Real.log z.1.2)/2:=by dsimp only [θ];field_simp;ring
   refine Prod.ext (Prod.ext ?_ ?_) rfl
   · change Real.exp ((Real.log z.1.1+Real.log z.1.2)/2)*Real.exp (κ*θ z+w z.2)=z.1.1
     rw [cancel,←Real.exp_add];convert Real.exp_log zv.1 using 2 <;> ring
   · change Real.exp ((Real.log z.1.1+Real.log z.1.2)/2)*Real.exp (-(κ*θ z+w z.2))=z.1.2
     rw [cancel,←Real.exp_add];convert Real.exp_log zv.2 using 2 <;> ring
 let B:OpenPartialHomeomorph (ℝ×ℝ×C) (Ω×C):=
   {toFun:=X,invFun:=Y,source:=U,target:=V,map_source':=xpos,map_target':=fun z _=>Real.exp_pos _,left_inv':=inv₁,right_inv':=inv₂,
    open_source:=isOpen_lt continuous_const continuous_fst,
    open_target:=(isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter (isOpen_lt continuous_const (continuous_snd.comp continuous_fst)),
    continuousOn_toFun:=fwd.continuous.continuousOn,continuousOn_invFun:=fun z hz=>(back z hz).continuousAt.continuousWithinAt}
 exact ⟨B,rfl,rfl,fun _=>rfl,fun _=>rfl,fwd,back⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_positive_material_radius_time_and_smooth_angular_normalization_have_one_smooth_inverse_which_reads_the_identical_angle_on_the_full_positive_quadrant
