import TOD2_REALIZATION_MP_ACTUAL_ORIGINAL_FINITE_CUT_WIDTH_PRODUCTION_R2
import TOD2_REALIZATION_MP_ACTUAL_POLAR_ACCESS_IS_TRUE_HOMEOMORPH
import TOD2_REALIZATION_MP_ACTUAL_ORIGINAL_RADIAL_CUT_TEMPORAL_AND_SPACELIKE_R5

/-! The physical support of each actual MP cut correction lies
strictly within the same optical cone; the same radial direction
is read on the original outside point, including arbitrary angles. -/
namespace EMClassification.MPCenters
open Set Function KNConverse ConverseGlue
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {k:ℕ}

def OriginalMPFiniteCutData.slope (P:MPCenters k) (B:OriginalMPFiniteIngoingData P)
    (D:OriginalMPFiniteCutData P B) (i:Fin k) (r:ℝ) : ℝ :=
  D.χ P B i r*((P.mass i/r+P.actualMPRegularBase i)^2-D.cutC i)

theorem OriginalMPFiniteCutData.slope_is_below_same_physical_optical_cone
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (D:OriginalMPFiniteCutData P B)
    (i:Fin k) (x:P.Exterior) :
    let r:=mpActualAmbientRadius (P.center i) x.val
    |D.slope P B i r|<(P.H x)^2 := by
  intro r
  let e:=mpActualPhysicalPolarHomeomorph (P.center i)
  let y : {x:Spatial // x≠P.center i}:=⟨x.val,x.property i⟩
  let n:KNUnitDirection:=(e.symm y).2
  have r0 : 0<r:=(norm_MP_actual_ambient_radius_smooth_away _ _ (x.property i)).2
  have x₀ : P.actualMPBlowupPosition i r n.val=x.val :=
    congrArg Subtype.val (e.apply_symm_apply y)
  have hx : ∀j,P.actualMPBlowupPosition i r n.val≠P.center j :=
    fun j=>x₀.symm ▸ x.property j
  have x₁ : (⟨P.actualMPBlowupPosition i r n.val,hx⟩:P.Exterior)=x:=Subtype.ext x₀
  have H0 : 0<P.H x := by
    rw [←P.actualMPAmbientH_is_original_H x]
    exact P.actualMPAmbientH_pos x.val
  let f:=(P.mass i/r+P.actualMPRegularBase i)^2-D.cutC i
  let χ:=D.χ P B i r
  have χb : 0≤χ∧χ≤1 := (mp_actual_original_cut_bump_has_exact_inner_outer_plateaux
    (D.cutWidth i) (D.width_pos i)).2.1 r
  change |χ*f|<(P.H x)^2
  by_cases R:r<2*D.cutWidth i
  · obtain ⟨F,H⟩:=D.matter_cap i r n ⟨r0,R⟩ hx
    rw [x₁] at H
    have f0 : 0<f := F
    rw [abs_of_nonneg (mul_nonneg χb.1 f0.le)]
    exact ((mul_le_mul_of_nonneg_right χb.2 f0.le).trans_eq (one_mul f)).trans_lt H
  · have z : χ=0 := (mp_actual_original_cut_bump_has_exact_inner_outer_plateaux
      (D.cutWidth i) (D.width_pos i)).2.2.2 _ (not_lt.mp R)
    rw [z,zero_mul,abs_zero]
    exact sq_pos_of_pos H0

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.OriginalMPFiniteCutData.slope_is_below_same_physical_optical_cone
