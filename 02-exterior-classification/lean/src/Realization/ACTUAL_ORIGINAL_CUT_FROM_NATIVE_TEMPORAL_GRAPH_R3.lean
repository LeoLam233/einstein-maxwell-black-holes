import TOD2_REALIZATION_ACTUAL_NATIVE_TEMPORAL_LEVEL_ACAUSAL_IN_GLUED_AMBIENT_R2
import TOD2_REALIZATION_ACTUAL_TEMPORAL_GRAPH_IS_SPACELIKE_R2

/-! Install a genuine smooth temporal hypersurface in the same original
ambient. Each of the five requirements of OriginalCut comes from its
actual inclusion, old physical tensors, and native causal-word lift. -/
namespace EMClassification.ConverseGlue
open Set Function Topology
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1460000
local notation "E" => SpaceTimeModel
variable {S X M:Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace M]
  [ChartedSpace SpaceModel S] [ChartedSpace E X] [ChartedSpace E M]
  [IsManifold STModel ∞ X] [IsManifold STModel ∞ M] [Nonempty X]

theorem original_ambient_actual_temporal_graph_is_original_cut
    (f:X→M) (h:IsOpenEmbedding f)
    (A:∀x,installedOpenChart («E»:=E) f h x∈atlas E M)
    (g:MetricField X) (v:(x:X)→TVec x) (G:MetricField M) (V:(x:M)→TVec x)
    (J:X→E≃L[ℝ]E) (DJ:∀x,(J x).toContinuousLinearMap=mfderiv STModel STModel f x)
    (read:∀x a b,G (f x) (J x a) (J x b)=g x a b)
    (orient:∀x u,FutureCausal G V (f x) (J x u)↔FutureCausal g v x u)
    (Lg:LorentzSignature G) (v₀:∀x,g x (v x) (v x)<0)
    (τ:X→ℝ) (τs:ContMDiff STModel RModel ∞ τ)
    (T:∀x u,FutureCausal g v x u→0<(show ℝ from mfderiv STModel RModel τ x u))
    (R:∀p q:(range f:Set M),CausalReach G V p.val q.val→CausalIn G V (range f) p q)
    (c:ℝ) (j:S→X) (Js:ContMDiff CutModel STModel ∞ j)
    (Ji:∀x,Injective (mfderiv CutModel STModel j x)) (Je:IsEmbedding j)
    (Jr:range j={x|τ x=c}) (C:IsConnected (univ:Set S)) :
    ∃cut:OriginalCut (S:=S) G V,cut.inclusion=f∘j := by
  have F₀ (x:X):ContMDiffAt STModel STModel ∞ f x:=
    (original_installed_actual_smooth_inclusion_and_local_inverse («E»:=E) f h x (A x)).1
  have F : ContMDiff STModel STModel ∞ f:=fun x=>F₀ x
  have L : LorentzSignature g:=by
    intro x
    obtain ⟨U,hU⟩:=Lg (f x)
    exact ⟨(J x).trans U,fun a b=>(read x a b).symm.trans (hU (J x a) (J x b))⟩
  have Js₀ (x:S):τ (j x)=c:=by
    have H : j x∈range j:=mem_range_self x
    rwa [Jr] at H
  have P := original_cut_same_temporal_level_is_spacelike j g v L v₀ Js Ji τ c Js₀
    (fun _=>τs.contMDiffAt.mdifferentiableAt (by simp)) (fun x=>T (j x))
  have SP : Spacelike G (f∘j):=by
    intro x u U
    have W:=mfderiv_comp_apply x ((F₀ (j x)).mdifferentiableAt (by simp))
      (Js.contMDiffAt.mdifferentiableAt (by simp)) u
    have E₀ : (mfderiv CutModel STModel (f∘j) x u:E)=J (j x) (mfderiv CutModel STModel j x u):=
      W.trans (congrArg (fun A₀:E→L[ℝ]E=>A₀ (mfderiv CutModel STModel j x u)) (DJ (j x))).symm
    unfold InducedMetric
    rw [E₀]
    exact lt_of_lt_of_eq (P x u U) (read (j x) _ _).symm
  have C₀ : IsConnected (range (f∘j)):=by
    rw [←Set.image_univ]
    exact C.image _ (F.continuous.comp Js.continuous).continuousOn
  have A₀ : Acausal G V (range (f∘j)):=by
    rw [range_comp,Jr]
    exact actual_native_temporal_level_is_acausal_in_same_original_ambient
      f h A g v G V J DJ orient τ τs T R c
  exact ⟨⟨f∘j,h.isEmbedding.comp Je,F.comp Js,C₀,A₀,SP⟩,rfl⟩

omit [ChartedSpace E X] [ChartedSpace E M] [IsManifold STModel ∞ X] [IsManifold STModel ∞ M] [Nonempty X] in
theorem original_actual_cut_same_exterior_level_has_no_edge_within_exterior
    (f:X→M) (F:IsOpenEmbedding f) (τ:X→ℝ) (C:Continuous τ) (c:ℝ) :
    Disjoint (sliceEdge (f '' {x|τ x=c})) (range f) := by
  have D : IsClosed {x:X|τ x=c}:=isClosed_eq C continuous_const
  have Q : f ⁻¹' closure (f '' {x|τ x=c})={x|τ x=c}:=
    F.isOpenMap.preimage_closure_image F.injective F.continuous _ D
  have R : closure (f '' {x|τ x=c})∩range f=f '' {x|τ x=c}:=by
    rw [←image_preimage_eq_inter_range,Q]
  rw [Set.disjoint_left]
  intro x X Y
  change x∈closure (f '' {z|τ z=c}) ∧ x∉f '' {z|τ z=c} at X
  exact X.2 (R ▸ ⟨X.1,Y⟩)

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_ambient_actual_temporal_graph_is_original_cut
#print axioms EMClassification.ConverseGlue.original_actual_cut_same_exterior_level_has_no_edge_within_exterior
