import TOD2_REALIZATION_MP_ACTUAL_FINITE_CUT_NATIVE_CLOCK_FORMULA_R3
import TOD2_REALIZATION_MP_ACTUAL_CUT_SLOPE_PHYSICAL_AT_SAME_POINT_R2
import TOD2_REALIZATION_MP_ACTUAL_ORIGINAL_RADIAL_FIRST_PHYSICAL_JET

/-! Differentiate the same global clock along the true physical
Cartesian projections. No artificial auxiliary cut is inserted. -/
namespace EMClassification.MPCenters
open Set Function KNConverse ConverseGlue
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
variable {k:ℕ}

theorem OriginalMPFiniteCutData.nativeClock_true_derivative
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (D:OriginalMPFiniteCutData P B)
    (γ:ℝ→P.actualMPExteriorOpen) (t a:ℝ) (v:Spatial)
    (dt:HasDerivAt (fun s=>axisRead 0 (γ s).val) a t)
    (dx:HasDerivAt (fun s=>normMPNativeSpatialProjection (γ s).val) v t) :
    let x:=γ t
    let p:=normMPNativeSpatialProjection x.val
    let r:=fun i=>P.mpActualOriginalExteriorRadius i x
    HasDerivAt (D.nativeClock P B∘γ)
      (a+∑i:Fin k,D.slope P B i (r i)*(spatialDot (p-P.center i) v/r i)) t := by
  intro x p r
  have d (i:Fin k) : HasDerivAt (fun s=>D.W P B i (P.mpActualOriginalExteriorRadius i (γ s)))
      (D.slope P B i (r i)*(spatialDot (p-P.center i) v/r i)) t := by
    have X:=P.actual_mp_exterior_in_original_spatial_model x i
    have A:=mp_actual_original_radius_has_same_radial_HasDerivAt
      (fun s:ℝ=>normMPNativeSpatialProjection (γ s).val) t v (P.center i) dx X
    have r0 : 0<r i := (norm_MP_actual_ambient_radius_smooth_away _ _ X).2
    have h := (D.clock_receipts P B i 0).2.1 (r i) r0
    exact h.comp t A
  exact dt.add (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>d i))

theorem OriginalMPFiniteCutData.nativeClock_strict_rate_on_actual_future
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (D:OriginalMPFiniteCutData P B)
    (x:P.actualMPExteriorOpen) (a:ℝ) (v:Spatial) :
    let τ:=axisRead 0 x.val
    let p:=normMPNativeSpatialProjection x.val
    let y:P.Exterior:=⟨p,P.actual_mp_exterior_in_original_spatial_model x⟩
    let r:=fun i=>P.mpActualOriginalExteriorRadius i x
    P.metric (τ,y) (a,v) (a,v)≤0→ P.metric (τ,y) (a,v) (1,0)<0→
      0<a+∑i:Fin k,D.slope P B i (r i)*(spatialDot (p-P.center i) v/r i) := by
  intro τ p y r C F
  classical
  let q:=fun i:Fin k=>D.slope P B i (r i)*(spatialDot (p-P.center i) v/r i)
  have qi (i:Fin k) (R:2*D.cutWidth i≤r i):q i=0 := by
    have Z : D.χ P B i (r i)=0 :=
      (mp_actual_original_cut_bump_has_exact_inner_outer_plateaux (D.cutWidth i) (D.width_pos i)).2.2.2 _ R
    change D.χ P B i (r i)*((P.mass i/r i+P.actualMPRegularBase i)^2-D.cutC i)*
      (spatialDot (p-P.center i) v/r i)=0
    rw [Z,zero_mul,zero_mul]
  change 0<a+∑i:Fin k,q i
  by_cases E:∃i,r i<2*D.cutWidth i
  · obtain ⟨i,I⟩:=E
    have E₀ (j:Fin k) (J:j≠i):q j=0 := by
      have A:=P.mp_actual_original_attachment_open_targets_pairwise_disjoint
        B.maxWidth B.center_sep B.width B.width_le i j (Ne.symm J)
      have R:B.width j≤r j := by
        by_contra! H
        exact Set.disjoint_left.mp A (I.trans (D.support_inside i)) H
      exact qi j ((D.support_inside j).le.trans R)
    rw [Finset.sum_eq_single i (fun j _ J=>E₀ j J) (fun J=>(J (Finset.mem_univ i)).elim)]
    let n:=mpActualSamePuncturedDirection (P.center i)
      ⟨p,P.actual_mp_exterior_in_original_spatial_model x i⟩
    have N : spatialDot n.val v=spatialDot (p-P.center i) v/r i := by
      change spatialDot ((r i)⁻¹ • (p-P.center i)) v=_
      unfold spatialDot
      simp only [div_eq_mul_inv,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]
      ring
    have L:=D.slope_is_below_same_physical_optical_cone P B i y
    have J:0<a+D.slope P B i (r i)*spatialDot n.val v :=
      (P.mp_actual_original_radial_cut_strictly_temporal_and_spacelike y τ
        (D.slope P B i (r i)) n.val n.property L).1 a v C F
    rw [N] at J
    exact J
  · have Q (i:Fin k):q i=0:=qi i (not_lt.mp (fun X=>E ⟨i,X⟩))
    simp only [Q,Finset.sum_const_zero,add_zero]
    have Y:0<P.H y:=zero_lt_one.trans_le (norm_mp_actual_harmonic_margin P y).1
    have L : |(0:ℝ)|<(P.H y)^2:=by rw [abs_zero];exact sq_pos_of_pos Y
    let n:=B.polarAnchor
    have Z:=(P.mp_actual_original_radial_cut_strictly_temporal_and_spacelike y τ
      0 n.val n.property L).1 a v C F
    rwa [zero_mul,add_zero] at Z

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.OriginalMPFiniteCutData.nativeClock_true_derivative
#print axioms EMClassification.MPCenters.OriginalMPFiniteCutData.nativeClock_strict_rate_on_actual_future
