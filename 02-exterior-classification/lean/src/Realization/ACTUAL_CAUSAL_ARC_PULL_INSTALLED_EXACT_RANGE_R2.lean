import TOD2_REALIZATION_ACTUAL_GLUE_NATIVE_INVERSE_ON_WHOLE_TRUE_RANGE_R3
import TOD2_REALIZATION_ACTUAL_CAUSAL_WORD_TRUE_SMOOTH_MAP_TRANSPORT_R2

/-! Exact inverse capture of one genuine causal segment contained
in one real open physical patch. This keeps the entire original
time interval and the true differentiated velocities, including
when a segment endpoint lies on an attached root. -/
namespace EMClassification.ConverseGlue
open Set Function Filter Topology
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
local notation "E" => SpaceTimeModel

variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace E X] [ChartedSpace E Y] [IsManifold STModel ∞ X] [IsManifold STModel ∞ Y]

theorem original_actual_causal_arc_pull_in_same_installed_physical_range
    (f:X→Y) (h:IsOpenEmbedding f) [Nonempty X]
    (A:∀x,installedOpenChart («E» := E) f h x∈atlas E Y)
    (g:MetricField X) (v:(x:X)→TVec x) (G:MetricField Y) (V:(y:Y)→TVec y)
    (J:X→E≃L[ℝ]E) (DJ:∀x,(J x).toContinuousLinearMap=mfderiv STModel STModel f x)
    (Q:∀x u w,G (f x) (J x u) (J x w)=g x u w)
    (Z:∀x,V (f x)=J x (v x))
    (γ:ℝ→Y) (a b:ℝ) (C:ContinuousOn γ (Icc a b))
    (D:∀s∈Ioo a b,MDifferentiableAt RModel STModel γ s∧FutureCausal G V (γ s) (velocity γ s))
    (room:∀s∈Icc a b,γ s∈range f) :
    ∃c:ℝ→X,ContinuousOn c (Icc a b)∧(∀s∈Icc a b,f (c s)=γ s)∧
      (∀s∈Ioo a b,MDifferentiableAt RModel STModel c s∧FutureCausal g v (c s) (velocity c s)) := by
  let m:=Function.invFun f
  let c:=m∘γ
  obtain ⟨_,R,_,Mc,Jr⟩:=original_actual_installed_inverse_on_full_exact_range f h A
  have cR (s:ℝ) (S:s∈Icc a b):f (c s)=γ s := R (γ s) (room s S)
  refine ⟨c,Mc.continuousOn.comp C room,cR,fun s S=>?_⟩
  have S₀:=Ioo_subset_Icc_self S
  have F₀ := cR s S₀
  have dc : MDifferentiableAt STModel STModel m (γ s) :=
    ((Mc (γ s) (room s S₀)).contMDiffAt (h.isOpen_range.mem_nhds (room s S₀))).mdifferentiableAt (by simp)
  have Dc : MDifferentiableAt RModel STModel c s:=dc.comp s (D s S).1
  refine ⟨Dc,?_⟩
  have vd : (velocity c s:E)=mfderiv STModel STModel m (γ s) (velocity γ s) :=
    mfderiv_comp_apply s dc (D s S).1 (show TangentSpace RModel s from (1:ℝ))
  have JP : J (c s) (velocity c s)=velocity γ s := by
    have H := Jr (c s) (velocity γ s)
    have H₀ : (show E from mfderiv STModel STModel f (c s)
      (mfderiv STModel STModel m (f (c s)) (velocity γ s)))=velocity γ s:=H
    rw [F₀,←vd] at H₀
    exact (congrArg (fun L:E→L[ℝ]E=>L (velocity c s)) (DJ (c s))).trans H₀
  have q0 := Q (c s) (velocity c s) (velocity c s)
  have q1 := Q (c s) (velocity c s) (v (c s))
  have W := Z (c s)
  change (V (f (c s)):E)=_ at W
  rw [JP,F₀] at q0
  rw [JP,←W,F₀] at q1
  exact ⟨q0 ▸ (D s S).2.1,q1 ▸ (D s S).2.2⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_causal_arc_pull_in_same_installed_physical_range
