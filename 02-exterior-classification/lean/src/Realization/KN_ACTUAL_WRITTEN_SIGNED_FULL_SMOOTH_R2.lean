import TOD2_REALIZATION_KN_ACTUAL_AXIAL_ROTATION_SMOOTH_CHARTS
import TOD2_REALIZATION_KN_ACTUAL_SIGNED_BL_TRANSITION_SMOOTH_R2
import TOD2_REALIZATION_KN_ACTUAL_SPHERICAL_COLLAR_TRANSITION_R6

/-! Actual four coordinate slots of the signed model overlap in
every source/target sphere chart. Radial time/rotation primitives
are those in the original Hausdorff gluing, including both roots. -/
namespace EMClassification.KNConverse
open Set Function
open scoped ContDiff
noncomputable section
set_option autoImplicit false

abbrev KNFourProductModel := ℝ×ℝ×(ℝ×ℝ)

def knOriginalWrittenSignedFull (P:Parameters) (s:ℝ)
    (i j:Fin 3) (b c:Bool) (x:KNFourProductModel) : KNFourProductModel :=
  (x.1-s*originalKNExteriorClockCorrection P x.2.1,x.2.1,
     knActualSphereHemisphereChart j c (knRotateUnitDirection
       (-s*originalKNExteriorAzimuthCorrection P x.2.1) ((knActualSphereHemisphereChart i b).symm x.2.2)))

theorem kn_actual_signed_full_product_smooth_on_actual_overlap
    (P:Parameters) (s:ℝ) (i j:Fin 3) (b c:Bool) :
    ContDiffOn ℝ ∞ (knOriginalWrittenSignedFull P s i j b c)
      {x:KNFourProductModel|outer P<x.2.1 ∧ x.2.2∈originalPoleDisk} := by
  let S := {x:KNFourProductModel|outer P<x.2.1 ∧ x.2.2∈originalPoleDisk}
  have R : ContDiff ℝ ∞ (fun x:KNFourProductModel=>x.2.1) := contDiff_fst.comp contDiff_snd
  have X : ContDiffOn ℝ ∞ (fun x:KNFourProductModel=>x.2.2) S :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have J : MapsTo (fun x:KNFourProductModel=>x.2.2) S originalPoleDisk := fun x h=>h.2
  have A : ContDiffOn ℝ ∞ (originalKNExteriorClockCorrection P) (Ioi (outer P)) :=
    fun r hr=>(kn_actual_outer_clock_and_azimuth_smooth P r hr).1.contDiffWithinAt
  have B : ContDiffOn ℝ ∞ (originalKNExteriorAzimuthCorrection P) (Ioi (outer P)) :=
    fun r hr=>(kn_actual_outer_clock_and_azimuth_smooth P r hr).2.contDiffWithinAt
  have MR : MapsTo (fun x:KNFourProductModel=>x.2.1) S (Ioi (outer P)) := fun x h=>h.1
  have K := A.comp R.contDiffOn MR
  have Z : ContDiffOn ℝ ∞ (fun x:KNFourProductModel=> -s*originalKNExteriorAzimuthCorrection P x.2.1) S :=
    contDiffOn_const.mul (B.comp R.contDiffOn MR)
  have L := kn_actual_axial_rotation_preserves_written_smoothness S _ _ Z X J i j b c
  have T : ContDiffOn ℝ ∞ (fun x:KNFourProductModel=>x.1-s*originalKNExteriorClockCorrection P x.2.1) S :=
    contDiff_fst.contDiffOn.sub (contDiffOn_const.mul K)
  exact T.prodMk (R.contDiffOn.prodMk L)

theorem kn_actual_signed_full_product_reads_original_forward
    (P:Parameters) (s lo hi:ℝ) (i j:Fin 3) (b c:Bool)
    (x:KNSignedCollarCarrier lo hi) (hx:outer P<x.2.1.val)
    (X:x.2.2∈(knActualSphereHemisphereChart i b).source) :
    let out := knSignedCollarToExterior P s lo hi x
    (out.1,out.2.1.val,knActualSphereHemisphereChart j c out.2.2)=
      knOriginalWrittenSignedFull P s i j b c
        (x.1,x.2.1.val,knActualSphereHemisphereChart i b x.2.2) := by
  unfold knOriginalWrittenSignedFull knSignedCollarToExterior
  dsimp only
  rw [dite_eq_left hx,(knActualSphereHemisphereChart i b).left_inv X]

theorem kn_actual_signed_full_product_reads_original_inverse
    (P:Parameters) (s lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi)
    (i j:Fin 3) (b c:Bool) (x:KNExteriorCarrier P) (hx:x.2.1.val<hi)
    (X:x.2.2∈(knActualSphereHemisphereChart i b).source) :
    let out := knExteriorToSignedCollar P s lo hi hl hh x
    (out.1,out.2.1.val,knActualSphereHemisphereChart j c out.2.2)=
      knOriginalWrittenSignedFull P (-s) i j b c
        (x.1,x.2.1.val,knActualSphereHemisphereChart i b x.2.2) := by
  unfold knOriginalWrittenSignedFull knExteriorToSignedCollar
  dsimp only
  rw [dite_eq_left hx,(knActualSphereHemisphereChart i b).left_inv X,neg_neg,neg_mul,sub_neg_eq_add]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_signed_full_product_smooth_on_actual_overlap
#print axioms EMClassification.KNConverse.kn_actual_signed_full_product_reads_original_forward
#print axioms EMClassification.KNConverse.kn_actual_signed_full_product_reads_original_inverse
