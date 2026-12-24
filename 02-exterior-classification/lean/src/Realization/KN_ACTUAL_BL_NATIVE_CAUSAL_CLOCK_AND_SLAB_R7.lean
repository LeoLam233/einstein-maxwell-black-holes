
import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_PHYSICAL_METRIC_R7
import TOD2_REALIZATION_KN_ACTUAL_CAUSAL_DIAMOND_WITHIN_TRUE_BL_SLAB_R2
import TOD2_REALIZATION_ACTUAL_GLOBAL_HYPERBOLICITY_FROM_PHYSICAL_SLABS_R9

/-! Integrate the exact all-pole BL tangent prices on each original
causal piece and telescope the original finite words. The angular
price closes the physical clock metric; the logarithmic price keeps
the entire true diamond away from the missing horizon. -/
namespace EMClassification.KNConverse
open Set Function Metric
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

variable (P:Parameters) [ChartedSpace SpaceTimeModel (KNExteriorCarrier P)]

theorem kn_actual_native_BL_physical_piece_clock_and_log_budget
    (V:(x:KNExteriorCarrier P)→TVec x) (D:Set (KNExteriorCarrier P))
    (VD:∀ x∈D,knActualNativeBLVelocity P x (V x)=knActualBLObserverSlots P x.2.1.val x.2.2.val)
    (JD:∀ (i:Fin 5) x,x∈D→MDifferentiableAt STModel RModel (knExteriorGenuineObservations P i) x)
    (TC:Continuous (fun x:KNExteriorCarrier P=>x.1))
    (RC:Continuous (fun x:KNExteriorCarrier P=>x.2.1.val))
    (x y:D) (C:CausalPieceIn (knActualNativeBLMetric P) V D x y) :
    x.val.1≤y.val.1 ∧ y.val.2.1.val-x.val.2.1.val≤y.val.1-x.val.1 ∧
      (-Real.log (y.val.2.1.val-outer P))-(-Real.log (x.val.2.1.val-outer P))≤
        (1/P.M)*(y.val.1-x.val.1) := by
  obtain ⟨c,c0,c1,dom,Cc,Cv⟩:=C
  let t:=fun s:ℝ=>(c s).1
  let r:=fun s:ℝ=>(c s).2.1.val
  let dt:=fun s:ℝ=>actualManifoldClockScalarDifferential (knExteriorGenuineObservations P 0) (c s) (velocity c s)
  let dr:=fun s:ℝ=>actualManifoldClockScalarDifferential (knExteriorGenuineObservations P 1) (c s) (velocity c s)
  let l:=fun s:ℝ=>Real.log (r s-outer P)
  have tC : ContinuousOn t (Icc (0:ℝ) 1) := TC.comp_continuousOn Cc
  have rC : ContinuousOn r (Icc (0:ℝ) 1) := RC.comp_continuousOn Cc
  have r0 (s:ℝ) : 0<r s-outer P := sub_pos.mpr (c s).2.1.property
  have lC : ContinuousOn l (Icc (0:ℝ) 1) :=
    (rC.sub continuousOn_const).log (fun s _=>(r0 s).ne')
  have tD (s:ℝ) (S:s∈Ioo (0:ℝ) 1) : HasDerivAt t (dt s) s :=
    actual_manifold_observable_along_same_piece_has_chart_derivative c (knExteriorGenuineObservations P 0)
      s (Cv s S).1 (JD 0 _ (dom ⟨S.1.le,S.2.le⟩))
  have rD (s:ℝ) (S:s∈Ioo (0:ℝ) 1) : HasDerivAt r (dr s) s :=
    actual_manifold_observable_along_same_piece_has_chart_derivative c (knExteriorGenuineObservations P 1)
      s (Cv s S).1 (JD 1 _ (dom ⟨S.1.le,S.2.le⟩))
  have lD (s:ℝ) (S:s∈Ioo (0:ℝ) 1) : HasDerivAt l (dr s/(r s-outer P)) s :=
    ((rD s S).sub_const _).log (r0 s).ne'
  have price (s:ℝ) (S:s∈Ioo (0:ℝ) 1) : 0<dt s∧|dr s|≤dt s∧|dr s|/(r s-outer P)≤(1/P.M)*dt s := by
    have H := kn_actual_same_native_BL_cone_prices_all_true_slots_and_log_radius P
      (c s) (V (c s)) (velocity c s) (VD _ (dom ⟨S.1.le,S.2.le⟩)) (Cv s S).2.1 (Cv s S).2.2
    exact ⟨H.1,H.2.1,H.2.2.1⟩
  have M : MonotoneOn t (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) tC
    · rw [interior_Icc]
      exact fun s S=>(tD s S).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s S
      rw [(tD s S).deriv]
      exact (price s S).1.le
  have R := norm_MP_actual_scalar_clock_derivative_budget r t dr dt 0 1 1 rC tC rD tD
    (fun s S=>by simpa only [one_mul] using (price s S).2.1) zero_le_one
  have L := norm_MP_actual_scalar_clock_derivative_budget l t (fun s=>dr s/(r s-outer P)) dt 0 1
    (1/P.M) lC tC lD tD
    (fun s S=>by rw [abs_div,abs_of_pos (r0 s)]; exact (price s S).2.2) zero_le_one
  have LE : -l 1 - -l 0≤(1/P.M)*(t 1-t 0) := by linarith only [(abs_le.mp L).1]
  have T := M ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one
  dsimp only [r,t,l] at T R LE
  rw [c0,c1] at T R LE
  exact ⟨T,by simpa only [one_mul] using (abs_le.mp R).2,LE⟩

theorem kn_actual_original_native_BL_exterior_GH_reduces_to_same_smooth_fields
    [IsManifold STModel ∞ (KNExteriorCarrier P)]
    (V:(x:KNExteriorCarrier P)→TVec x)
    (VD:∀x,knActualNativeBLVelocity P x (V x)=knActualBLObserverSlots P x.2.1.val x.2.2.val)
    (JC:∀i:Fin 5,Continuous (knExteriorGenuineObservations P i))
    (JD:∀ (i:Fin 5) x,MDifferentiableAt STModel RModel (knExteriorGenuineObservations P i) x)
    (gS:SmoothTwoTensor (knActualNativeBLMetric P))
    (gL:LorentzSignature (knActualNativeBLMetric P))
    (VC:ContinuousDirection V) (Vt:∀x,knActualNativeBLMetric P x (V x) (V x)<0) :
    GlobalHyperbolicityOn (knActualNativeBLMetric P) V univ := by
  let D:Set (KNExteriorCarrier P):=univ
  let T:=knExteriorGenuineObservations P 0
  let J:=knExteriorGenuineObservations P
  let K:=knActualNativeObservableClockCost P
  let g:=knActualNativeBLMetric P
  have Tcont : Continuous T := JC 0
  have Rcont : Continuous (fun x:KNExteriorCarrier P=>x.2.1.val) := JC 1
  have K0 : 0≤K := kn_actual_native_observable_clock_cost_nonnegative P
  have piece (x y:D) (H:CausalPieceIn g V D x y) :=
    kn_actual_native_BL_physical_piece_clock_and_log_budget P V D (fun x _=>VD x)
      (fun i x _=>JD i x) Tcont Rcont x y H
  have clock : ActualPhysicalClockGeometry g V D (T∘Subtype.val) K := by
    apply actual_physical_clock_geometry_from_same_manifold_observables g V D T J K
      Tcont JC (fun x _=>JD 0 x) (fun i x _=>JD i x) ?_ ?_ K0
    · intro x y
      exact kn_actual_original_observations_control_actual_product_distance P x.val y.val
    · intro x _ v F
      have A := kn_actual_same_native_BL_cone_prices_all_true_slots_and_log_radius P x (V x) v (VD x) F.1 F.2
      exact ⟨A.1,A.2.2.2⟩
  have slab := kn_actual_true_BL_causal_diamond_compact_slab_supply P g V D (fun _=>mem_univ _)
    (fun x y h=>(piece x y h).1) (fun x y h=>(piece x y h).2.1) (fun x y h=>(piece x y h).2.2)
  exact actual_global_hyperbolicity_from_same_clock_and_compact_slabs gS gL VC Vt isOpen_univ
    (Tcont.comp continuous_subtype_val) K0 clock slab

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_BL_physical_piece_clock_and_log_budget
#print axioms EMClassification.KNConverse.kn_actual_original_native_BL_exterior_GH_reduces_to_same_smooth_fields
