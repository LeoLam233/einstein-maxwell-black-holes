import TOD2_REALIZATION_ACTUAL_OPEN_EMBEDDING_RANGE_HOMEOMORPH_R3
import TOD2_REALIZATION_ACTUAL_GLOBAL_HYPERBOLICITY_SAME_CAUSAL_HOMEOMORPH_R2
import TOD2_REALIZATION_ACTUAL_CAUSAL_WORD_TRUE_SMOOTH_MAP_TRANSPORT_R2

/-! Global hyperbolicity of the unchanged native exterior transfers
to its literal ambient open image using both actual causal words. -/
namespace EMClassification.ConverseGlue
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
local notation "E" => SpaceTimeModel
variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace E X] [ChartedSpace E Y]
  [IsManifold STModel ∞ X] [IsManifold STModel ∞ Y] [Nonempty X]

private def originalUnivSubtypeHomeomorph : (univ:Set X)≃ₜX where
  toFun:=Subtype.val
  invFun:=fun x=>⟨x,mem_univ x⟩
  left_inv _:=Subtype.ext rfl
  right_inv _:=rfl
  continuous_toFun:=continuous_subtype_val
  continuous_invFun:=continuous_id.subtype_mk _

theorem original_actual_native_global_hyperbolicity_in_its_same_ambient_exterior
    (f:X→Y) (h:IsOpenEmbedding f)
    (A:∀x,installedOpenChart («E»:=E) f h x∈atlas E Y)
    (g:MetricField X) (v:(x:X)→TVec x) (G:MetricField Y) (V:(y:Y)→TVec y)
    (J:X→E≃L[ℝ]E) (DJ:∀x,(J x).toContinuousLinearMap=mfderiv STModel STModel f x)
    (O:∀x u,FutureCausal G V (f x) (J x u)↔FutureCausal g v x u)
    (H:GlobalHyperbolicityOn g v univ) :
    GlobalHyperbolicityOn G V (range f) := by
  let D:=range f
  let ψ:=Function.invFun f
  let a:=originalActualOpenEmbeddingRangeHomeomorph f h
  let a₀: (univ:Set X)≃ₜ X:=originalUnivSubtypeHomeomorph
  let e:=a₀.trans a
  obtain ⟨Li,Ri,df,Ps,Inv⟩:=original_actual_installed_inverse_on_full_exact_range f h A
  have Pd (z:Y) (Z:z∈D):MDifferentiableAt STModel STModel ψ z:=
    (Ps.contMDiffAt (h.isOpen_range.mem_nhds Z)).mdifferentiableAt (by simp)
  have pfor : MapsTo f (univ:Set X) D:=fun x _=>mem_range_self x
  have pback : MapsTo ψ D (univ:Set X):=fun _ _=>mem_univ _
  have forward (x:X) (u:TVec x) (U:FutureCausal g v x u) :
      FutureCausal G V (f x) (mfderiv STModel STModel f x u) := by
    have E₀ : (show E from mfderiv STModel STModel f x u)=J x u:=
      (congrArg (fun B:E→L[ℝ]E=>B u) (DJ x)).symm
    exact (congrArg (fun w:E=>FutureCausal G V (f x) w) E₀).mpr ((O x u).mpr U)
  have F := actual_PH_confined_causal_words_map_by_true_derivative g v G V f univ D pfor
    h.continuous.continuousOn (fun x _=>df x) (fun x _ u U=>forward x u U)
  have Q (y:Y) (Y₀:y∈D) (w:TVec y) (W:FutureCausal G V y w) :
        FutureCausal g v (ψ y) (mfderiv STModel STModel ψ y w) := by
      obtain ⟨x,rfl⟩:=Y₀
      let a₁:E:=mfderiv STModel STModel ψ (f x) w
      have E₁:J x a₁=w:=(congrArg (fun L:E→L[ℝ]E=>L a₁) (DJ x)).trans (Inv x w)
      have Q₀:FutureCausal g v x a₁:=(O x a₁).mp (E₁.symm ▸ W)
      have E₂ : ψ (f x)=x:=Li x
      exact E₂.symm ▸ Q₀
  have B := actual_PH_confined_causal_words_map_by_true_derivative G V g v ψ D univ pback
    Ps.continuousOn Pd Q
  apply actual_PH_global_hyperbolicity_of_same_causal_homeomorphism g v G V univ D e _ H
  intro p q
  constructor
  · intro C
    exact F p q C
  · intro C
    have C' := B (e p) (e q) C
    have ep : (⟨ψ (e p).val,mem_univ _⟩:(univ:Set X))=p:=Subtype.ext (Li p.val)
    have eq : (⟨ψ (e q).val,mem_univ _⟩:(univ:Set X))=q:=Subtype.ext (Li q.val)
    exact ep ▸ eq ▸ C'

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_native_global_hyperbolicity_in_its_same_ambient_exterior
