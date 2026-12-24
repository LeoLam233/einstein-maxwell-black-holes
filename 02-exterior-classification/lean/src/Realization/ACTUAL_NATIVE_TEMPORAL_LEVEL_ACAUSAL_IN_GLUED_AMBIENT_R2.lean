import TOD2_REALIZATION_ACTUAL_GLUE_NATIVE_INVERSE_ON_WHOLE_TRUE_RANGE_R3
import TOD2_REALIZATION_ACTUAL_TEMPORAL_CUT_IS_ACAUSAL_FOR_SAME_CONFINED_WORDS_R3

/-! A real temporal native section is acausal in the actual ambient
once physical paths cannot leave and return to its open image. -/
namespace EMClassification.ConverseGlue
open Set Function Topology
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
local notation "E" => SpaceTimeModel

variable {X M:Type*} [TopologicalSpace X] [TopologicalSpace M]
  [ChartedSpace E X] [ChartedSpace E M] [IsManifold STModel ∞ X] [IsManifold STModel ∞ M]

theorem actual_native_temporal_level_is_acausal_in_same_original_ambient
    (f:X→M) (h:IsOpenEmbedding f) [Nonempty X]
    (A:∀x,installedOpenChart («E»:=E) f h x∈atlas E M)
    (g:MetricField X) (v:(x:X)→TVec x) (G:MetricField M) (V:(x:M)→TVec x)
    (J:X→E≃L[ℝ]E) (DJ:∀x,(J x).toContinuousLinearMap=mfderiv STModel STModel f x)
    (orient:∀x u,FutureCausal G V (f x) (J x u)↔FutureCausal g v x u)
    (τ:X→ℝ) (τs:ContMDiff STModel RModel ∞ τ)
    (T:∀x u,FutureCausal g v x u→0<(show ℝ from mfderiv STModel RModel τ x u))
    (R:∀p q:(range f:Set M),CausalReach G V p.val q.val→CausalIn G V (range f) p q)
    (c:ℝ) :
    Acausal G V (f '' {x|τ x=c}) := by
  let D:=range f
  let ψ:=Function.invFun f
  let q:=τ ∘ ψ
  obtain ⟨Li,Ri,df,Ps,Inv⟩:=original_actual_installed_inverse_on_full_exact_range f h A
  have QC : ContinuousOn q D:=τs.continuous.comp_continuousOn Ps.continuousOn
  have Pd (z:M) (Z:z∈D) : MDifferentiableAt STModel STModel ψ z :=
    (Ps.contMDiffAt (h.isOpen_range.mem_nhds Z)).mdifferentiableAt (by simp)
  have Qd (z:M) (Z:z∈D):MDifferentiableAt STModel RModel q z :=
    (τs.contMDiffAt.mdifferentiableAt (by simp)).comp z (Pd z Z)
  have Qt (z:M) (Z:z∈D) (w:TVec z) (W:FutureCausal G V z w) :
      0<(show ℝ from mfderiv STModel RModel q z w) := by
    obtain ⟨x,rfl⟩:=Z
    let a : E:=mfderiv STModel STModel ψ (f x) w
    have e : ψ (f x)=x:=Li x
    have E₀ : J x a=w :=
      (congrArg (fun L:E→L[ℝ]E=>L a) (DJ x)).trans (Inv x w)
    have W₀ : FutureCausal G V (f x) (J x a) := E₀.symm ▸ W
    have V₀:FutureCausal g v x a:=(orient x a).mp W₀
    have H := mfderiv_comp_apply_of_eq (f x)
      (τs.contMDiffAt.mdifferentiableAt (by simp)) (Pd (f x) (mem_range_self x)) e w
    change (show ℝ from mfderiv STModel RModel q (f x) w)=_ at H
    exact H.symm ▸ T x a V₀
  apply actual_temporal_scalar_level_is_acausal_on_real_confined_exterior
    G V D q QC Qd Qt _ ?_ c ?_ R
  · rintro z ⟨x,_,rfl⟩
    exact mem_range_self x
  · rintro z ⟨x,X,rfl⟩
    change τ (ψ (f x))=c
    exact (congrArg τ (show ψ (f x)=x from Li x)).trans X

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_native_temporal_level_is_acausal_in_same_original_ambient
