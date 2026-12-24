import C30RLead14AffineSameGermR3
import C30RLead14WrittenConnectionR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

def c30rLead14JointTiltEvent (b : SpaceTimeModel) (P : SpaceTimeModel≃L[ℝ]SpaceTimeModel) :
    ℝ×SpaceTimeModel→ℝ×SpaceTimeModel :=
  fun z=>(z.1,b+P z.2)

theorem c30rLead14_joint_tilt_event_smooth (b : SpaceTimeModel) (P : SpaceTimeModel≃L[ℝ]SpaceTimeModel) :
    ContDiff ℝ ∞ (c30rLead14JointTiltEvent b P) :=
  contDiff_fst.prodMk (contDiff_const.add (P.contDiff.comp contDiff_snd))

set_option maxHeartbeats 0 in
/-- Pull back the same real coefficient family through the one fixed
affine change. All of the tilted metric slots, determinant sign, frame
and future vertical price are those of the original physical family. -/
theorem c30rLead14_real_affine_pullback_family_keeps_its_exact_lorentz_room
    (G : ℝ→Cov2) (O : Set (ℝ×SpaceTimeModel)) (Oo : IsOpen O)
    (gS : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) O)
    (gD : ∀ z∈O,(G z.1 z.2).det<0)
    (gSym : ∀ s z,(G s z).transpose=G s z)
    (F : ∀ z∈O,∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,chartB (G z.1) z.2 a b=graphMinkowskiPair (J a) (J b))
    (v : SpaceModel) (b : SpaceTimeModel)
    (time : ∀ z∈O,chartB (G z.1) z.2 (actualAxisRepack.symm (1,v))
      (actualAxisRepack.symm (1,v))<0) :
    let P := c30rLead14TiltWritten v
    let E := c30rLead14JointTiltEvent b P
    let U := E ⁻¹' O
    let H := fun s=>nullFluxBoxMetric (G s) b P
    IsOpen U∧(∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>H z.1 z.2 i j) U) ∧
    (∀ z∈U,(H z.1 z.2).det<0) ∧ (∀ s z,(H s z).transpose=H s z) ∧
    (∀ z∈U,∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,chartB (H z.1) z.2 a b=graphMinkowskiPair (J a) (J b)) ∧
    (∀ z∈U,chartB (H z.1) z.2 (eAxis 0) (eAxis 0)<0) := by
  intro P E U H
  have EC := c30rLead14_joint_tilt_event_smooth b P
  refine ⟨Oo.preimage EC.continuous,?_,?_,?_,?_,?_⟩
  · intro i j
    have old (q : ℝ×SpaceTimeModel) : H q.1 q.2 i j=
      chartB (G (E q).1) (E q).2 (P (eAxis i)) (P (eAxis j)) :=
      nullFluxBoxMetric_pair (G q.1) b P q.2 i j
    simp_rw [old,chartB_eval]
    apply ContDiffOn.sum
    intro a _
    apply ContDiffOn.sum
    intro l _
    exact ((gS a l).comp EC.contDiffOn (fun _ r=>r)).mul contDiffOn_const
  · intro z Z
    unfold H nullFluxBoxMetric
    apply lorentzMetric_det_negative
    · exact gD (E z) Z
    · rw [fluxTransferMatrix_det]
      exact P.toLinearEquiv.isUnit_det'.ne_zero
  · intro s z
    change ((fluxTransferMatrix P.toContinuousLinearMap).transpose*G s (b+P z)*
      fluxTransferMatrix P.toContinuousLinearMap).transpose=
      (fluxTransferMatrix P.toContinuousLinearMap).transpose*G s (b+P z)*
      fluxTransferMatrix P.toContinuousLinearMap
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,gSym,Matrix.mul_assoc]
  · intro q Q
    obtain ⟨J,EJ⟩ := F (E q) Q
    refine ⟨P.trans J,?_⟩
    intro a l
    change chartB (nullFluxBoxMetric (G q.1) b P) q.2 a l=_
    rw [nullFluxBoxMetric_bilinear]
    exact EJ (P a) (P l)
  · intro q Q
    change chartB (nullFluxBoxMetric (G q.1) b P) q.2 (eAxis 0) (eAxis 0)<0
    rw [nullFluxBoxMetric_bilinear,c30rLead14_written_tilt_tall_axis_is_the_timelike_old_column]
    exact time (E q) Q

/-- Stationarity is read in the original spatial coordinate, not in the
tilted vertical coordinate. The correct old labels have a nonzero
spatial shear across tilted times. -/
theorem c30rLead14_tilted_stationarity_is_read_in_the_original_labels
    (G : Cov2) (v : SpaceModel) (O : Set SpaceTimeModel)
    (A : SpaceModel→Matrix Ix4 Ix4 ℝ)
    (stationary : ∀ z∈O,G z=A (actualAxisRepack z).2) :
    ∃ A' : SpaceModel→Matrix Ix4 Ix4 ℝ,
      ∀ z∈(c30rLead14TiltWritten v) ⁻¹' O,
      nullFluxBoxMetric G 0 (c30rLead14TiltWritten v) z=
        A' (actualGraphAffineTiltedOldSpatialRead v (actualAxisRepack z)) := by
  let P := c30rLead14TiltWritten v
  let K := fluxTransferMatrix P.toContinuousLinearMap
  refine ⟨fun y=>K.transpose*A y*K,?_⟩
  intro z Z
  change K.transpose*G (0+P z)*K=_
  rw [zero_add,stationary (P z) Z,c30rLead14_written_tilt_pays_its_exact_old_time_and_space_columns]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_real_affine_pullback_family_keeps_its_exact_lorentz_room
#print axioms EMClassification.Tod4.c30rLead14_tilted_stationarity_is_read_in_the_original_labels
