import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SIGNED_METRIC_AND_FARADAY
import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_FARADAY_SMOOTH

namespace EMClassification.KNConverse
open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem kn_actual_original_signed_native_faraday_is_smooth
    (P:Parameters) (U:Opens ℝ) [ChartedSpace SpaceTimeModel (KNTrueOpenProduct U)]
    [IsManifold STModel ∞ (KNTrueOpenProduct U)]
    (C:∀i:Fin 5,ContMDiff STModel RModel ∞ (knGenuineProductObservations U i))
    (R:∀r:U,0<r.val) (Qe Qm:ℝ) : SmoothTwoTensor (knActualNativeOpenFaraday P U Qe Qm) := by
  intro p e u v
  let J:=knGenuineProductObservations U
  let f:=fun i:Fin 5=>J i∘e.symm
  let L:=fun (i:Fin 5) (w:SpaceTimeModel) (z:SpaceTimeModel)=>fderiv ℝ (f i) z w
  have H (i:Fin 5) (z:SpaceTimeModel) (w:SpaceTimeModel) (Z:z∈e.target) :=
    actual_native_scalar_observable_and_directional_derivative_in_chart (J i) (C i) p z w Z
  let o:=fun z=>knNativeDyonicPencil P.spin (f 1 z) Qe Qm (fun i=>f i.succ.succ z)
    ((L 0 u z,L 1 u z),fun i=>L i.succ.succ u z) ((L 0 v z,L 1 v z),fun i=>L i.succ.succ v z)
  have S : ContDiffOn ℝ ∞ o e.target := by
    intro z Z
    have rr : 0<f 1 z := by
      change 0<(e.symm z).2.1.val
      exact R (e.symm z).2.1
    exact (kn_native_dyonic_bilinear_uses_only_smooth_scalar_rows P.spin Qe Qm z (f 1)
      (fun i=>f i.succ.succ) (L 0 u) (L 0 v) (L 1 u) (L 1 v)
      (fun i=>L i.succ.succ u) (fun i=>L i.succ.succ v)
      (H 1 z u Z).1 (fun i=>(H i.succ.succ z u Z).1)
      (H 0 z u Z).2.1 (H 0 z v Z).2.1 (H 1 z u Z).2.1 (H 1 z v Z).2.1
      (fun i=>(H i.succ.succ z u Z).2.1) (fun i=>(H i.succ.succ z v Z).2.1) rr).contDiffWithinAt
  apply S.congr
  intro z Z
  let x:=e.symm z
  let j:=mfderiv STModel STModel e.symm z
  have E (w:SpaceTimeModel) : knActualNativeOpenVelocity U x (j w)=
      ((L 0 w z,L 1 w z),fun i=>L i.succ.succ w z) :=
    Prod.ext (Prod.ext (H 0 z w Z).2.2.symm (H 1 z w Z).2.2.symm)
      (funext fun i=>(H i.succ.succ z w Z).2.2.symm)
  change knActualNativeOpenFaraday P U Qe Qm x (j u) (j v)=o z
  rw [(kn_actual_native_signed_metric_and_Faraday_exact_same_genuine_columns P U 1 Qe Qm x (j u) (j v)).2,E,E]
  rfl

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_signed_native_faraday_is_smooth
