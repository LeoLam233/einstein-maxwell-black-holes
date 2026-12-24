import TOD2_REALIZATION_KN_ACTUAL_ONLY_INGOING_BL_SMOOTH_OBSERVER
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_EXTERIOR_GLOBAL_HYPERBOLICITY_R9
import TOD2_REALIZATION_ACTUAL_INTERPOLATED_NATIVE_OBSERVERS_SAME_FUTURE_R2
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_BL_VELOCITY_INJECTIVE_R7

/-! The true BL observer preserves its full physical future cone.
It interpolates solely with the original ingoing observer. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
local notation "E" => SpaceTimeModel
local notation "W" => KNModelVelocity

theorem kn_actual_single_ingoing_BL_observer_same_old_future_on_whole_native_exterior
    (P:Parameters) (lo hi ρ:ℝ) (ρ0:0<ρ) (lo0:0≤lo)
    (hl:lo<outer P) (hh:outer P<hi) (cap:outer P+2*ρ≤hi)
    (B:∀r∈Ioo lo hi,-radialA P r<radialDelta P r∧radialDelta P r≤radialA P r/2) :
    let X:=KNExteriorCarrier P
    let K:=KNSignedCollarCarrier lo hi
    let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
    let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let g:=knActualNativeBLMetric P
    let O:=knActualNativeBLObserver P
    ∀V:(x:X)→TVec x,
    (∀x:X,knActualNativeBLVelocity P x (V x)=
      ((knActualOnlyIngoingBLObserverTime P ρ x,knActualOnlyIngoingBLObserverRadial P ρ x),
        fun j=>knActualOnlyIngoingBLObserverAxial P ρ x*actualAxisTangent x.2.2.val j))→
    (∀x,g x (V x) (V x)<0)∧(∀x u,FutureCausal g V x u↔FutureCausal g O x u) := by
  intro X K
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let g:=knActualNativeBLMetric P
  let O:=knActualNativeBLObserver P
  change ∀V:(x:X)→TVec x,_→_
  intro V H
  have GH := kn_actual_original_native_BL_exterior_is_globally_hyperbolic P
  have D (x:X):knActualNativeBLVelocity P x (O x)=
      ((1,0),fun j=>horizonShift P x.2.1.val (actualAxisSquare x.2.2.val)*actualAxisTangent x.2.2.val j) := by
    have F : ContMDiff RModel STModel ∞ (knActualBLObserverCurve P x) :=
      (kn_actual_native_observer_curve_jointly_smooth P).comp (contMDiff_id.prodMk contMDiff_const)
    exact kn_actual_manifold_BL_observer_has_its_own_true_slots P x
      (F.contMDiffAt.mdifferentiableAt (by simp))
      (fun i=>(kn_actual_native_observations_smooth_in_published_atlas P i).contMDiffAt.mdifferentiableAt (by simp))
  have both (x:X) : g x (V x) (V x)<0 ∧ ∀u:TVec x,FutureCausal g V x u↔FutureCausal g O x u := by
    let r:=x.2.1.val
    let n:=x.2.2.val
    let χ:=knActualOnlyIngoingBump P ρ r
    let J:=knActualNativeBLVelocity P x
    have inj : Injective J:=kn_actual_original_native_BL_velocity_injective_on_its_true_tangent P x
    have old := GH.2.2.2.1 x
    by_cases Xhi:r<hi
    · let e (ε:ℝ):=knOriginalSphericalCollarTransition P ε lo hi hl hh
      let y (ε:ℝ):K:=(e ε).symm x
      have target (ε:ℝ):x∈(e ε).target:=Xhi
      have src (ε:ℝ):y ε∈(e ε).source:=(e ε).map_target (target ε)
      have ey (ε:ℝ):(e ε) (y ε)=x:=(e ε).right_inv (target ε)
      let s (ε:ℝ) (h:ε^2=1):TVec x:=mfderiv STModel STModel (e ε) (y ε)
        (knActualNativeSignedObserver P lo hi ε h (y ε))
      have Wd (ε:ℝ) (j:ε^2=1):J (s ε j)=knActualNativeSignedObserverInBL P ε r n := by
        have K := kn_actual_signed_observer_reads_all_original_BL_rows_on_overlap
          P ε lo hi j lo0 hl hh B (y ε) (src ε)
        change knActualNativeBLVelocity P ((e ε) (y ε)) (s ε j)=_ at K
        rw [ey ε] at K
        exact K
      have OC (ε:ℝ) (j:ε^2=1):FutureTimelike g O x (s ε j) := by
        have K := kn_actual_native_signed_observer_points_into_same_BL_future_on_whole_overlap
          P lo hi ε j lo0 hl hh B (y ε) (src ε)
        change FutureTimelike g O ((e ε) (y ε)) (s ε j) at K
        rwa [ey ε] at K
      let vp:=s 1 (by norm_num)
      have eq : V x=(1-χ) • O x+χ • vp := by
        apply inj
        rw [map_add,map_smul,map_smul,D x,Wd,H x]
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · change 1+χ*(radialA P r/radialDelta P r)=
            (1-χ)*1+χ*(1+radialA P r/radialDelta P r)
          ring
        · change -χ=(1-χ)*0+χ*(-1)
          ring
        · funext j
          change ((1-χ)*horizonShift P r (actualAxisSquare n)+χ*(P.spin/radialA P r+P.spin/radialDelta P r))*actualAxisTangent n j=
              (1-χ)*(horizonShift P r (actualAxisSquare n)*actualAxisTangent n j)+
                χ*((P.spin/radialA P r+P.spin/radialDelta P r)*actualAxisTangent n j)
          ring
      obtain ⟨L,LR⟩:=GH.2.1 x
      have χB := (kn_actual_only_ingoing_bump_smooth_and_exact_plateaux P ρ ρ0).2.1 r
      have Q := actual_lorentz_same_future_observers_can_be_interpolated
        (g x) L LR (O x) vp old (OC 1 (by norm_num)).1 (OC 1 (by norm_num)).2 χ χB.1 χB.2
      have vneg : g x (V x) (V x)<0 := by
        rw [eq]
        exact Q.1
      refine ⟨vneg,fun u=>?_⟩
      have nz (C : FutureCausal g V x u∨FutureCausal g O x u) : u≠0 := by
        intro H
        rcases C with C|C
        · have H₀:=C.2
          rw [H,map_zero,zero_apply] at H₀
          exact (lt_irrefl _) H₀
        · have H₀:=C.2
          rw [H,map_zero,zero_apply] at H₀
          exact (lt_irrefl _) H₀
      constructor
      · intro C
        have K := C.2
        rw [eq] at K
        exact ⟨C.1,(Q.2 u (nz (Or.inl C)) C.1).mp K⟩
      · intro C
        refine ⟨C.1,?_⟩
        rw [eq]
        exact (Q.2 u (nz (Or.inr C)) C.1).mpr C.2
    · have z : χ=0 := (kn_actual_only_ingoing_bump_smooth_and_exact_plateaux P ρ ρ0).2.2.2 r ((show outer P+2*ρ/3≤outer P+2*ρ by linarith only [ρ0]).trans (cap.trans (not_lt.mp Xhi)))
      have eq : V x=O x := by
        apply inj
        rw [H x,D x]
        change ((1+χ*(radialA P r/radialDelta P r),-χ),
          fun j=>((1-χ)*horizonShift P r (actualAxisSquare n)+χ*(P.spin/radialA P r+P.spin/radialDelta P r))*actualAxisTangent n j)=_
        simp only [z,zero_mul,add_zero,sub_zero,one_mul,neg_zero]
        rfl
      refine ⟨?_,fun u=>?_⟩
      · rw [eq]
        exact old
      · unfold FutureCausal
        rw [eq]
  exact ⟨fun x=>(both x).1,fun x=>(both x).2⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_single_ingoing_BL_observer_same_old_future_on_whole_native_exterior
