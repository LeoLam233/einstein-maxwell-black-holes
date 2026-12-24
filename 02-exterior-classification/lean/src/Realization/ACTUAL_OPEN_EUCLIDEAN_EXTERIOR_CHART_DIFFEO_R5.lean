import TOD2_REALIZATION_ACTUAL_GLUE_NATIVE_INVERSE_ON_WHOLE_TRUE_RANGE_R3
import TOD2_REALIZATION_ACTUAL_EUCLIDEAN_OPEN_SUBTYPE_COLUMNS_R3
import MODEL_FOUNDATION_R3

/-! Actual native diffeomorphism on the full original exterior.
The chosen extension off the open set is not used in any proof. -/
namespace EMClassification.ConverseGlue
open Set Filter Function Topology TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
local notation "E" => SpaceTimeModel
variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]

theorem original_actual_open_Euclidean_embedding_has_native_chartDiffeo
    (U:Opens E) (f:U→M) (F:IsOpenEmbedding f) (x₀:U)
    (A:∀x,installedOpenChart («E»:=E) f F x∈atlas E M)
    (J:U→E≃L[ℝ]E) (DJ:∀x,(J x).toContinuousLinearMap=mfderiv STModel STModel f x) :
    ∃C:ChartDiffeo (range f) (U:Set E),
      (∀x:U,C.toFun (f x)=x.val∧C.invFun x.val=f x)∧
      (∀x:U,∀u:E,(mfderiv STModel STModel C.toFun (f x) (J x u):E)=u)∧
      (∀x:U,∀u:E,(mfderiv STModel STModel C.invFun x.val u:E)=J x u) := by
  classical
  let _ : Nonempty U:=⟨x₀⟩
  let p:=Function.invFun f
  let q: M→E:=Subtype.val∘p
  let r: E→M:=fun z=>if Z:z∈(U:Set E) then f ⟨z,Z⟩ else f x₀
  obtain ⟨L,_R,df,Ps,Inv⟩:=original_actual_installed_inverse_on_full_exact_range f F A
  have T (x:U):extChartAt STModel x x=x.val:=actual_euclidean_open_subtype_forward_reads_the_original_value U x x
  have Ta (x:U):x.val∈(extChartAt STModel x).target:=by
    rw [←T x]
    exact mem_extChartAt_target x
  have Ca (x:U):(extChartAt STModel x).symm x.val=x:=by
    rw [←T x]
    exact (extChartAt STModel x).left_inv (mem_extChartAt_source x)
  have FR (x:U):r x.val=f x:=dite_eq_left x.property
  have Germ (x:U):r=ᶠ[𝓝 x.val](f∘(extChartAt STModel x).symm):=by
    let a:=extChartAt STModel x
    filter_upwards [U.isOpen.eventually_mem x.property,(isOpen_extChartAt_target x).eventually_mem (Ta x)] with z Z H
    have J₀ : a.symm z=(⟨z,Z⟩:U):=Subtype.ext
      (actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns U x z H 0).1
    change r z=f (a.symm z)
    rw [J₀,FR ⟨z,Z⟩]
  have Fs : ContMDiff STModel STModel ∞ f:=fun x=>
    (original_installed_actual_smooth_inclusion_and_local_inverse («E»:=E) f F x (A x)).1
  have qs : ContMDiffOn STModel STModel ∞ q (range f):=
    (contMDiff_subtype_val (I:=STModel) (U:=U)).comp_contMDiffOn Ps
  have as (x:U): ContMDiffAt STModel STModel ∞ (extChartAt STModel x).symm x.val:=
    (contMDiffOn_extChartAt_symm (n:=∞) x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds (Ta x))
  have rs : ContMDiffOn STModel STModel ∞ r U:=by
    intro z Z
    let x:U:=⟨z,Z⟩
    exact (((Fs.contMDiffAt).comp x.val (as x)).congr_of_eventuallyEq (Germ x)).contMDiffWithinAt
  have FQ (x:U):q (f x)=x.val:=congrArg Subtype.val (L x)
  let C:ChartDiffeo (range f) U :=
    {toFun:=q
     invFun:=r
     mapsTo:=fun x _=>(p x).property
     mapsInv:=fun x X=>⟨⟨x,X⟩,(FR ⟨x,X⟩).symm⟩
     left_inv:=by
       rintro _ ⟨x,rfl⟩
       rw [FQ,FR]
     right_inv:=by
       intro x X
       exact (congrArg q (FR ⟨x,X⟩)).trans (FQ ⟨x,X⟩)
     smooth:=qs
     inv_smooth:=rs}
  refine ⟨C,fun x=>⟨FQ x,FR x⟩,?_,?_⟩
  · intro x u
    have dp : MDifferentiableAt STModel STModel p (f x):=
      (Ps.contMDiffAt (F.isOpen_range.mem_nhds (mem_range_self x))).mdifferentiableAt (by simp)
    have dv : MDifferentiableAt STModel STModel (Subtype.val:U→E) (p (f x)):=
      (contMDiff_subtype_val (I:=STModel) (U:=U) (n:=∞)).contMDiffAt.mdifferentiableAt (by simp)
    have B := mfderiv_comp_apply (f x) dv dp (J x u)
    have W : (mfderiv STModel STModel p (f x) (J x u):E)=u:=by
      apply (J x).injective
      exact (congrArg (fun L:E→L[ℝ]E=>L _) (DJ x)).trans (Inv x (J x u))
    exact B.trans ((actual_euclidean_open_subtype_inclusion_derivative_is_true_identity U (p (f x)) _).trans W)
  · intro x u
    let a:=extChartAt STModel x
    have da : MDifferentiableAt STModel STModel a.symm x.val:=(as x).mdifferentiableAt (by simp)
    have d := mfderiv_comp_apply_of_eq x.val (df x) da (Ca x) u
    have T₀ := (actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns U x x.val (Ta x) u).2
    have J₀:=congrArg (fun K:E→L[ℝ]E=>K u) ((Germ x).mfderiv_eq (I:=STModel) (I':=STModel))
    exact J₀.trans (d.trans ((congrArg (fun v:E=>(mfderiv STModel STModel f x v:E)) T₀).trans
      (congrArg (fun L:E→L[ℝ]E=>L u) (DJ x)).symm))

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_open_Euclidean_embedding_has_native_chartDiffeo
