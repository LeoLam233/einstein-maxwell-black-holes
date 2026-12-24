import C30RSeatEndsOnTheEntireRegisteredMiddleOfTheOriginalCountingBodyTheActualTwoNormalMaterialWriterOwnsItsSmoothFourDimensionalInverseAtEveryPointOfOneGenuineOpenRoomR2
import C30RSeatEndsTheGenuineBoostBalancedNormalLegsHaveTheirExactOriginalNullTimeSignsAndAreOrthogonalToEveryAngularTangentOfTheSurfaceActuallyFixedByTheirPositiveReturnR3
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open ClassificationInput Tod4
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "L" => (ModelWithCorners.prod I₂ I₂)

theorem c30rTod5_the_real_smooth_reciprocal_angular_gauge_puts_the_same_signed_material_writer_in_its_own_balanced_normal_product
    {M C:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace C][ChartedSpace Ω C]
    (F:Ω×C→M)(w:C→ℝ)(smooth:ContMDiff I₂ RModel ∞ w)(x:C)
    (old:∀ᶠ z:Ω×C in 𝓝 (0,x),∃K:OpenPartialHomeomorph (Ω×C) M,
     z∈K.source ∧ F=ᶠ[𝓝 z]K ∧ ContMDiffAt L STModel ∞ F z ∧ ContMDiffAt STModel L ∞ K.symm (F z)):
    let Z:=fun z:Ω×C=>(trueNormalFibreMove (Real.exp (-w z.2)) z.1,z.2)
    let Y:=F∘Z
    (∀ᶠ z:Ω×C in 𝓝 (0,x),∃K:OpenPartialHomeomorph (Ω×C) M,
     z∈K.source ∧ Y=ᶠ[𝓝 z]K ∧ ContMDiffAt L STModel ∞ Y z ∧ ContMDiffAt STModel L ∞ K.symm (Y z)) := by
  intro Z Y
  let f:ℝ→Ω×C→Ω×C:=fun s z=>((Real.exp (s*w z.2)*z.1.1,Real.exp (-(s*w z.2))*z.1.2),z.2)
  have sm(s:ℝ):ContMDiff L L ∞ (f s):=by
    have fst:ContMDiff L I₂ ∞ (fun z:Ω×C=>z.1):=contMDiff_fst
    have snd:ContMDiff L I₂ ∞ (fun z:Ω×C=>z.2):=contMDiff_snd
    have a:ContMDiff L RModel ∞ (fun z:Ω×C=>z.1.1):=
      (contDiff_fst:ContDiff ℝ ∞ (fun z:Ω=>z.1)).contMDiff.comp fst
    have b:ContMDiff L RModel ∞ (fun z:Ω×C=>z.1.2):=
      (contDiff_snd:ContDiff ℝ ∞ (fun z:Ω=>z.2)).contMDiff.comp fst
    have c:ContMDiff L RModel ∞ (fun z:Ω×C=>s*w z.2):=
      ((contDiff_const.mul contDiff_id):ContDiff ℝ ∞ (fun u:ℝ=>s*u)).contMDiff.comp (smooth.comp snd)
    have d:ContMDiff L RModel ∞ (fun z:Ω×C=>-(s*w z.2)):=
      (contDiff_neg:ContDiff ℝ ∞ (fun u:ℝ=>-u)).contMDiff.comp c
    have ca:ContMDiff L RModel ∞ (fun z:Ω×C=>Real.exp (s*w z.2)*z.1.1):=
      (Real.contDiff_exp.contMDiff.comp c).mul a
    have db:ContMDiff L RModel ∞ (fun z:Ω×C=>Real.exp (-(s*w z.2))*z.1.2):=
      (Real.contDiff_exp.contMDiff.comp d).mul b
    have pair:ContMDiff L (ModelWithCorners.prod RModel RModel) ∞
       (fun z:Ω×C=>(Real.exp (s*w z.2)*z.1.1,Real.exp (-(s*w z.2))*z.1.2)):=ca.prodMk db
    have pair':ContMDiff L I₂ ∞
       (fun z:Ω×C=>(Real.exp (s*w z.2)*z.1.1,Real.exp (-(s*w z.2))*z.1.2)):=
      (contMDiff_prod_module_iff _).2 ⟨ca,db⟩
    exact pair'.prodMk snd
  have back(s:ℝ)(z:Ω×C):f (-s) (f s z)=z:=by
    have e₁:Real.exp (-(s*w z.2))*Real.exp (s*w z.2)=1:=by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
    have e₂:Real.exp (s*w z.2)*Real.exp (-(s*w z.2))=1:=by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
    apply Prod.ext
    · apply Prod.ext
      · change Real.exp (-s*w z.2)*(Real.exp (s*w z.2)*z.1.1)=z.1.1
        rw [neg_mul,←mul_assoc,e₁,one_mul]
      · change Real.exp (-(-s*w z.2))*(Real.exp (-(s*w z.2))*z.1.2)=z.1.2
        rw [neg_mul,neg_neg,←mul_assoc,e₂,one_mul]
    · rfl
  let K:Ω×C≃ₜ(Ω×C):=
    { toFun:=f (-1), invFun:=f 1
      left_inv:=fun z=>by simpa only [neg_neg] using back (-1) z
      right_inv:=fun z=>back 1 z
      continuous_toFun:=(sm (-1)).continuous
      continuous_invFun:=(sm 1).continuous }
  have fz:Z=(K:Ω×C→Ω×C):=by
    funext z
    simp [Z,K,f,trueNormalFibreMove,neg_one_mul,neg_neg,div_eq_mul_inv,Real.exp_neg,mul_comm]
  have ref:K (0,x)=(0,x):=by simp [K,f]
  have near:Tendsto K (𝓝 (0,x)) (𝓝 (0,x)):=by
    have h:=K.continuous.tendsto (0,x)
    rw [ref] at h
    exact h
  filter_upwards [near.eventually old] with z hz
  obtain ⟨J,hj,fg,ss,si⟩:=hz
  let N:=K.toOpenPartialHomeomorph.trans J
  have same:Y=ᶠ[𝓝 z]N := by
    filter_upwards [fg.comp_tendsto (K.continuous.tendsto z)] with u h
    change F (Z u)=J (K u)
    rw [fz]
    exact h
  have src:z∈N.source:=⟨mem_univ _,hj⟩
  have ys:ContMDiffAt L STModel ∞ Y z:=by
    rw [show Y=F∘K from congrArg (fun k:Ω×C→Ω×C=>F∘k) fz]
    exact ss.comp z (sm (-1) z)
  have eq:Y z=F (K z):=congrArg (fun k:Ω×C→Ω×C=>F (k z)) fz
  have b:ContMDiffAt STModel L ∞ J.symm (Y z):=eq.symm ▸ si
  exact ⟨N,src,same,ys,(sm 1 (J.symm (Y z))).comp (Y z) b⟩

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [MeasurableSpace M][BorelSpace M]

/-- Only a genuine open germ of material fixed points is needed. -/
theorem c30rTod5_the_original_return_fixing_the_material_angular_germ_makes_its_same_two_physical_nonunit_eigenlegs_orthogonal_to_that_screen
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
    (H:ClassificationInput (M:=M) (S:=S))(q:C→M)(m:C)(T a:ℝ)(k n:SpaceTimeModel)
    (qs:MDifferentiableAt I₂ STModel q m)
    (fixed:(H.flow.eval T ∘ q)=ᶠ[𝓝 m]q)(gt:1<a)
    (plus:H.framePush T (q m) k=a • k)(minus:H.framePush T (q m) n=a⁻¹ • n):
    ∀v:Ω,let U:SpaceTimeModel:=mfderiv I₂ STModel q m v
    H.g (q m) U k=0 ∧ H.g (q m) U n=0:=by
  intro v U
  let p:=q m
  let G:ChartBilinear:=H.g p
  let D:SpaceTimeModel→L[ℝ]SpaceTimeModel:=H.framePush T p
  have df:MDifferentiableAt STModel STModel (H.flow.eval T) p:=(H.metric_stationary T).1.contMDiffAt.mdifferentiableAt (by simp)
  have ud:D U=U:=by
    have rc:=mfderiv_comp_apply m df qs v
    let J:Ω→L[ℝ]SpaceTimeModel:=mfderiv I₂ STModel (H.flow.eval T∘q) m
    let Q:Ω→L[ℝ]SpaceTimeModel:=mfderiv I₂ STModel q m
    change J v=D U at rc
    have d:=fixed.mfderiv_eq (I:=I₂) (I':=STModel)
    have dv:=congrArg (fun j:Ω→L[ℝ]SpaceTimeModel=>j v) d
    exact rc.symm.trans dv
  have eqp:H.flow.eval T p=p:=fixed.self_of_nhds
  have row(c:ℝ)(x:SpaceTimeModel)(eq:D x=c • x)(other:c≠1):G U x=0:=by
    have val:=H.framePush_pair T p U x
    change H.g (H.flow.eval T p) (D U) (D x)=G U x at val
    rw [eqp,ud,eq] at val
    change G U (c • x)=G U x at val
    rw [map_smul,smul_eq_mul] at val
    exact (mul_eq_zero.mp (show (c-1)*G U x=0 from by linarith only [val])).resolve_left (sub_ne_zero.mpr other)
  have ai:a⁻¹≠1:=by
    intro h
    exact (ne_of_gt gt) (by simpa only [inv_inv,inv_one] using congrArg (fun z:ℝ=>z⁻¹) h)
  exact ⟨row a k plus (ne_of_gt gt),row a⁻¹ n minus ai⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_real_smooth_reciprocal_angular_gauge_puts_the_same_signed_material_writer_in_its_own_balanced_normal_product
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_original_return_fixing_the_material_angular_germ_makes_its_same_two_physical_nonunit_eigenlegs_orthogonal_to_that_screen
