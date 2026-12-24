import TOD2_REALIZATION_KN_ACTUAL_OBSERVER_CURVE_TRUE_SLOTS_R10
import TOD2_REALIZATION_KN_ACTUAL_BL_SPATIAL_POSITIVITY_FROM_TRUE_CONE_R6
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_BL_VELOCITY_INJECTIVE_R7
import TOD2_REALIZATION_ACTUAL_CLOCK_NEGATIVE_LINE_LORENTZ_FRAME_R5

/-! The actual four-dimensional metric has the correct signature in
the genuine exterior tangent. The proof uses the true native BL clock
only outside, including both poles, without a polar coordinate split. -/
namespace EMClassification.KNConverse
open Set Function ConverseGlue
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

variable (P:Parameters) [ChartedSpace SpaceTimeModel (KNExteriorCarrier P)]

theorem kn_actual_native_exterior_clock_is_timelike_and_pays_Lorentz_signature
    (V:(x:KNExteriorCarrier P)→TVec x)
    (Jinj:∀ x,Injective (knActualNativeBLVelocity P x))
    (VJ:∀ x,knActualNativeBLVelocity P x (V x)=knActualBLObserverSlots P x.2.1.val x.2.2.val) :
    (∀ x,knActualNativeBLMetric P x (V x) (V x)<0)∧
    LorentzSignature (knActualNativeBLMetric P) := by
  have h (x:KNExteriorCarrier P) : knActualNativeBLMetric P x (V x) (V x)<0 ∧
      ∃ A:TVec x≃L[ℝ]SpaceTimeModel,∀ u v,
        knActualNativeBLMetric P x u v= -(A u 0*A v 0)+∑ i:Ix3,A u i.succ*A v i.succ := by
    let r:=x.2.1.val
    let n:=x.2.2.val
    let s:=actualAxisSquare n
    let κ:=radialDelta P r*sigma P r s/azimuthB P r s
    let J:=knActualNativeBLVelocity P x
    let B:=knActualNativeBLMetric P x
    let l : SpaceTimeModel→L[ℝ]ℝ := mfderiv STModel RModel (knExteriorGenuineObservations P 0) x
    let b:=knActualWholeSphereExteriorBilinear (radialA P r) P.spin (radialDelta P r) n
    have N : actualSphereSquare n=1 := by
      simpa only [n,actualSphereSquare,spatialDot,Fin.sum_univ_three,←pow_two] using x.2.2.property
    obtain ⟨K0,_⟩:=kn_actual_BL_observer_is_true_negative_clock_pairing P r n (J (V x))
      N x.2.1.property
    have K : 0<κ := K0
    have lV : l (V x)=1 := by
      change (J (V x)).1.1=1
      rw [show J (V x)=_ from VJ x]
      rfl
    have Bsym (u v:TVec x) : B u v=B v u :=
      kn_actual_bl_bilinear_is_symmetric (radialA P r) P.spin (radialDelta P r) n (J u) (J v)
    have dual (u:TVec x) : B u (V x)= -κ*l u := by
      change b (J u) (J (V x))= -κ*(J u).1.1
      rw [show J (V x)=_ from VJ x]
      exact (kn_actual_BL_observer_is_true_negative_clock_pairing P r n (J u) N x.2.1.property).2
    have pos (u:TVec x) (u0:l u=0) (U:u≠0) : 0<B u u := by
      change 0<b (J u) (J u)
      have h0 : (J u).1.1=0 := u0
      have hn : J u≠0 := by
        intro C
        apply U
        apply Jinj x
        exact C.trans (map_zero J).symm
      exact kn_actual_bl_spatial_square_strict_on_true_clock_kernel P r n N x.2.1.property
        (J u) h0 hn
    refine ⟨?_,actual_clock_dual_negative_line_and_positive_kernel_produce_Lorentz_CLE
      B l (V x) κ K lV Bsym dual pos⟩
    change B (V x) (V x)<0
    rw [dual,lV,mul_one]
    exact neg_neg_of_pos K
  exact ⟨fun x=>(h x).1,fun x=>(h x).2⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_exterior_clock_is_timelike_and_pays_Lorentz_signature
