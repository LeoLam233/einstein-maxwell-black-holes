
import TOD2_REALIZATION_ACTUAL_OPEN_SUBMANIFOLD_INCLUSION_TANGENT_IDENTITY_R2

/-! An extension of the true restriction to an open set carries
the identity germ on that open set, with its genuine derivative. -/
namespace EMClassification.ConverseGlue
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false

variable {E H M:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I:ModelWithCorners ℝ E H} [IsManifold I ∞ M]

def originalActualExtendOpenSubtype (U:Opens M) (p:U) (x:M):U := by
  classical
  exact if X:x∈(U:Set M) then ⟨x,X⟩ else p

theorem original_actual_extend_open_subtype_value_and_derivative (U:Opens M) (p:U) :
    let f:=originalActualExtendOpenSubtype U p
    (∀x:U,f x.val=x) ∧ ContMDiffOn I I ∞ f (U:Set M)∧
    ∀x∈(U:Set M),∀u:E,(mfderiv I I f x u:E)=u := by
  classical
  intro f
  have F (x:U):f x.val=x:=dite_eq_left x.property
  have W : EqOn ((Subtype.val:U→M)∘f) id U:=by
    intro x X
    exact congrArg Subtype.val (F ⟨x,X⟩)
  have Fs:ContMDiffOn I I ∞ f U:=by
    intro x X
    apply (ContMDiffWithinAt.subtypeVal_comp_iff U f U x).mp
    exact (contMDiff_id.contMDiffOn.congr W) x X
  refine ⟨F,Fs,?_⟩
  intro x X u
  have a:MDifferentiableAt I I f x:=(Fs.contMDiffAt (U.isOpen.mem_nhds X)).mdifferentiableAt (by simp)
  have b:MDifferentiableAt I I (Subtype.val:U→M) (f x):=
    (contMDiff_subtype_val (I:=I) (U:=U) (n:=∞)).contMDiffAt.mdifferentiableAt (by simp)
  have d:=mfderiv_comp_apply x b a u
  have germ : ((Subtype.val:U→M)∘f) =ᶠ[𝓝 x] id :=
    (U.isOpen.eventually_mem X).mono (fun _ Y=>W Y)
  have e:=germ.mfderiv_eq (I:=I) (I':=I)
  have id₀: (mfderiv I I ((Subtype.val:U→M)∘f) x u:E)=u:=
    congrArg (fun L:E→L[ℝ]E=>L u) (e.trans (mfderiv_id (I:=I) (x:=x)))
  have Q:=original_actual_open_manifold_subtype_inclusion_owns_identity_mfderiv (I:=I) U (f x)
  have r := congrArg (fun L:E→L[ℝ]E=>L (mfderiv I I f x u)) Q
  exact (d.trans r).symm.trans id₀

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_extend_open_subtype_value_and_derivative
