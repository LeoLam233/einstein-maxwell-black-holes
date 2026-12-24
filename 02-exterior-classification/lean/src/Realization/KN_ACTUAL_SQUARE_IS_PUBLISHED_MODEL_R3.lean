import CLASSIFICATION_TARGET_G_R2
import TOD2_REALIZATION_KN_ACTUAL_AXIAL_COMPLETE_SQUARE_R3

/-! The pointwise conformal, causality and collar results are
about the same Kerr--Newman metric as the published Lean target.
This bridge does not move to an independently posed exterior. -/
namespace EMClassification.KNParameters
open KNConverse
open scoped BigOperators
noncomputable section
set_option autoImplicit false

def toPhysicalConverse (p:KNParameters) : KNConverse.Parameters :=
  ⟨p.mass,p.spin,Real.sqrt p.qsq,p.mass_pos,by
    rw [Real.sq_sqrt (by unfold qsq;positivity)]
    unfold qsq
    linarith only [p.discriminant_nonneg]⟩

theorem actual_converse_has_published_root (p:KNParameters) :
    KNConverse.outer p.toPhysicalConverse=p.outerRadius := by
  have h : 0≤p.qsq := by unfold qsq;positivity
  unfold KNConverse.outer KNConverse.gap KNParameters.outerRadius
  change p.mass+Real.sqrt (p.mass^2-p.spin^2-(Real.sqrt p.qsq)^2)=_
  rw [Real.sq_sqrt h]

theorem actual_converse_has_published_delta (p:KNParameters) (r:ℝ) :
    KNConverse.radialDelta p.toPhysicalConverse r=p.delta r := by
  have h : 0≤p.qsq := by unfold qsq;positivity
  unfold KNConverse.radialDelta KNConverse.radialA KNParameters.delta
  change r^2+p.spin^2-2*p.mass*r+(Real.sqrt p.qsq)^2=_
  rw [Real.sq_sqrt h]

theorem actual_converse_axial_square_reads_published_metric
    (p:KNParameters) (x:p.Point) (v:KNParameters.Slot) :
    actualKNAmbientSphereSquare p.toPhysicalConverse x.2.1.val v.1 v.2.1 x.2.2.val v.2.2=
      p.metric x v v := by
  let n := x.2.2.val
  let r := x.2.1.val
  have hn := x.2.2.property
  have n1 : actualAxisSquare n=1-(n 2)^2 := by
    change n 0^2+n 1^2=1-(n 2)^2
    change spatialDot n n=1 at hn
    simp [spatialDot,Fin.sum_univ_three,pow_two] at hn ⊢
    linarith only [hn]
  have S : KNConverse.sigma p.toPhysicalConverse r (actualAxisSquare n)=p.sigma r n := by
    rw [n1]
    unfold KNConverse.sigma KNConverse.radialA KNParameters.sigma
    change r^2+p.spin^2-p.spin^2*(1-n 2^2)=r^2+p.spin^2*n 2^2
    ring
  have Q : KNConverse.radialA p.toPhysicalConverse r-KNConverse.radialDelta p.toPhysicalConverse r=
      2*p.mass*r-p.qsq := by
    rw [actual_converse_has_published_delta]
    unfold KNConverse.radialA KNParameters.delta
    change r^2+p.spin^2-(r^2+p.spin^2-2*p.mass*r+p.qsq)=_
    ring
  have D : actualSphereSquare v.2.2=spatialDot v.2.2 v.2.2 := by
    simp [actualSphereSquare,spatialDot,Fin.sum_univ_three,pow_two]
  have W : smoothAzimuthSphereForm n v.2.2=axisForm n v.2.2 := rfl
  change actualKNAmbientSphereSquare p.toPhysicalConverse r v.1 v.2.1 n v.2.2=_
  unfold actualKNAmbientSphereSquare actualAzimuthSurplus KNParameters.metric
  dsimp only
  rw [S,Q,actual_converse_has_published_delta,D,W,n1]
  unfold toPhysicalConverse KNConverse.radialA KNParameters.sigma
  ring

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.actual_converse_has_published_root
#print axioms EMClassification.KNParameters.actual_converse_has_published_delta
#print axioms EMClassification.KNParameters.actual_converse_axial_square_reads_published_metric
