import TOD2_REALIZATION_MP_ACTUAL_POLAR_ACCESS_IS_TRUE_HOMEOMORPH
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_OPEN_PRODUCT_OBSERVABLES
import TOD2_REALIZATION_MP_ACTUAL_COMPACT_NATIVE_DIAMOND_R10
import TOD2_REALIZATION_MP_ACTUAL_SIGNED_UNIFORM_COMPACT_PHYSICAL_COLLAR
import TOD2_REALIZATION_MP_ACTUAL_OPPOSITE_COLLAR_SEPARATION_R3

/-! The positive side of a genuine MP signed collar maps to the
actual open punctured spacetime tail of its own real center.
The time coordinate is the true singular shift, and both maps
are exact inverses in the old Cartesian manifold. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
variable {k:ℕ}
local notation "E" => SpaceTimeModel

def mpActualOriginalCenterNearExterior (P:MPCenters k) (i:Fin k) (δ:ℝ) :
    Opens P.actualMPExteriorOpen := ⟨{x | mpActualAmbientRadius (P.center i)
      (normMPNativeSpatialProjection x.val)<δ},
    isOpen_lt ((mp_actual_physical_center_radius_continuous (P.center i)).comp
      (normMPNativeSpatialProjection.continuous.comp continuous_subtype_val)) continuous_const⟩

abbrev MPActualPositiveCollar (δ:ℝ) := KNTrueOpenProduct (knSignedOpenRadial 0 δ)

theorem actual_mp_physical_positive_radius_away_from_its_own_center
    (P:MPCenters k) (i:Fin k) (r:ℝ) (R:0<r) (n:KNUnitDirection) :
    P.actualMPBlowupPosition i r n.val≠P.center i := by
  intro H
  have A:=mp_actual_Euclidean_radius_of_true_positive_radial_blowup (P.center i) r R.le n
  change mpActualAmbientRadius (P.center i) (P.actualMPBlowupPosition i r n.val)=r at A
  rw [H,show mpActualAmbientRadius (P.center i) (P.center i)=0 by simp [mpActualAmbientRadius,spatialDot]] at A
  exact R.ne' A.symm

def mpActualOriginalPositiveCollarHomeomorph
    (P:MPCenters k) (i:Fin k) (ε δ:ℝ)
    (sep:∀r∈Ioo (0:ℝ) δ,∀n:KNUnitDirection,∀j:Fin k,j≠i→
      P.actualMPBlowupPosition i r n.val≠P.center j) :
    MPActualPositiveCollar δ ≃ₜ P.mpActualOriginalCenterNearExterior i δ := by
  let X:=MPActualPositiveCollar δ
  let V:=P.mpActualOriginalCenterNearExterior i δ
  let r:=fun z:X=>z.2.1.val
  let sphere:=fun z:X=>z.2.2
  let η:=mpActualSignedShiftPrimitive (P.mass i) (P.actualMPRegularBase i)
  let Q:=fun z:X=>P.actualMPBlowupPosition i (r z) (sphere z).val
  let T:=fun z:X=>z.1-ε*η (r z)
  let f:=fun z:X=>actualMPAssembleCartesian (T z,Q z)
  have RR (z:X) : mpActualAmbientRadius (P.center i) (Q z)=r z :=
    mp_actual_Euclidean_radius_of_true_positive_radial_blowup (P.center i) (r z) z.2.1.property.1.le (sphere z)
  have fT (z:X):axisRead 0 (f z)=T z:=(actual_mp_assemble_cartesian_reads_both_true_coordinates (T z,Q z)).1
  have fQ (z:X):normMPNativeSpatialProjection (f z)=Q z:=(actual_mp_assemble_cartesian_reads_both_true_coordinates (T z,Q z)).2
  have fE (z:X) : f z∈P.actualMPExteriorOpen := by
    rintro ⟨j,J⟩
    have Rj : Q z=P.center j := (fQ z).symm.trans J.symm
    by_cases I:j=i
    · subst j
      exact P.actual_mp_physical_positive_radius_away_from_its_own_center i (r z) z.2.1.property.1 (sphere z) Rj
    · exact sep (r z) z.2.1.property (sphere z) j I Rj
  have fV (z:X) : (⟨f z,fE z⟩:P.actualMPExteriorOpen)∈V := by
    change mpActualAmbientRadius (P.center i) (normMPNativeSpatialProjection (f z))<δ
    rw [fQ,RR]
    exact z.2.1.property.2
  let F:X→V:=fun z=>⟨⟨f z,fE z⟩,fV z⟩
  let s:=fun y:V=>normMPNativeSpatialProjection y.val.val
  have se (y:V):s y≠P.center i:=P.actual_mp_exterior_in_original_spatial_model y.val i
  let b:=fun y:V=>mpActualAmbientRadius (P.center i) (s y)
  have b0 (y:V):0<b y:=(norm_MP_actual_ambient_radius_smooth_away (P.center i) (s y) (se y)).2
  let n:=fun y:V=>mpActualSamePuncturedDirection (P.center i) ⟨s y,se y⟩
  let R:V→X:=fun y=>(axisRead 0 y.val.val+ε*η (b y),⟨b y,⟨b0 y,y.property⟩⟩,n y)
  have be (z:X):b (F z)=r z:=(congrArg (mpActualAmbientRadius (P.center i)) (fQ z)).trans (RR z)
  have nq (z:X):n (F z)=sphere z := by
    have h := (mpActualPhysicalPolarHomeomorph (P.center i)).left_inv
      (⟨r z,z.2.1.property.1⟩,sphere z)
    let w: {x:Spatial//x≠P.center i}:=⟨Q z,
      P.actual_mp_physical_positive_radius_away_from_its_own_center i (r z) z.2.1.property.1 (sphere z)⟩
    have A : (⟨s (F z),se (F z)⟩:{x:Spatial//x≠P.center i})=w := Subtype.ext (fQ z)
    exact (congrArg (mpActualSamePuncturedDirection (P.center i)) A).trans (congrArg Prod.snd h)
  have SQ (y:V) : P.actualMPBlowupPosition i (b y) (n y).val=s y := by
    have h:=(mpActualPhysicalPolarHomeomorph (P.center i)).right_inv ⟨s y,se y⟩
    exact congrArg Subtype.val h
  have le (z:X):R (F z)=z := by
    apply Prod.ext
    · change axisRead 0 (f z)+ε*η (b (F z))=z.1
      rw [fT,be]
      unfold T
      ring
    · exact Prod.ext (Subtype.ext (be z)) (nq z)
  have ri (y:V):F (R y)=y := by
    apply Subtype.ext
    apply Subtype.ext
    change actualMPAssembleCartesian (T (R y),Q (R y))=y.val.val
    have HT : T (R y)=axisRead 0 y.val.val := by
      change axisRead 0 y.val.val+ε*η (b y)-ε*η (b y)=_
      ring
    rw [HT,show Q (R y)=s y from SQ y]
    exact actual_mp_assemble_cartesian_recovers_same_original_point y.val.val
  have ηC {Y:Type} [TopologicalSpace Y] (a:Y→ℝ) (A:Continuous a) (a0:∀y,0<a y) :
      Continuous (η∘a) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact ((norm_MP_actual_shift_primitive_derivative (P.mass i) (P.actualMPRegularBase i)
      (a y) (a0 y)).continuousAt.comp A.continuousAt)
  have rC : Continuous r:=continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have nC : Continuous sphere:=continuous_snd.comp continuous_snd
  have QC : Continuous Q:=continuous_const.add (rC.smul (continuous_subtype_val.comp nC))
  have etaR : Continuous (fun z:X=>η (r z)):=ηC (Y:=X) r rC (fun z:X=>z.2.1.property.1)
  have TC : Continuous T:=continuous_fst.sub (continuous_const.mul etaR)
  have FC : Continuous F := (actual_mp_assemble_cartesian_is_continuous.comp (TC.prodMk QC)).subtype_mk _
    |>.subtype_mk _
  have sC : Continuous s:=normMPNativeSpatialProjection.continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)
  have bC : Continuous b:=(mp_actual_physical_center_radius_continuous (P.center i)).comp sC
  have N : Continuous n := (continuous_snd.comp
    (mpActualPhysicalPolarHomeomorph (P.center i)).symm.continuous).comp (sC.subtype_mk _)
  have tC : Continuous (fun y:V=>axisRead 0 y.val.val):=(axisRead 0).continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)
  have RC : Continuous R:=(tC.add (continuous_const.mul (ηC (Y:=V) b bC b0))).prodMk
    ((bC.subtype_mk _).prodMk N)
  exact ⟨⟨F,R,le,ri⟩,FC,RC⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.actual_mp_physical_positive_radius_away_from_its_own_center
#print axioms EMClassification.MPCenters.mpActualOriginalPositiveCollarHomeomorph
