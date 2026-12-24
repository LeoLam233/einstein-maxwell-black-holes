import integration_tod3.RestActualOriginalHarmonicCofinality
import integration_tod3.StationaryActualTwistUnshiftedAF
import integration_tod3.StationaryActualTwistTailNormalize

/-! The twist has one original zero at infinity. Cofinality of the
same solved harmonic chart carries this normalization onto every
moving harmonic ray, with no restarted additive constant. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Tod4 StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def restMassActualOriginalHarmonicTwist
    (H : ClassificationInput (M:=M) (S:=S)) (ψ : M→ℝ)
    (a : ℝ) (a0 : 0<a) (v : SpaceModel) (k : SpaceTimeModel→SpaceTimeModel) (z : SpaceTimeModel) : ℝ :=
  (a⁻¹)^2*ψ (restMassActualOriginalHarmonicTailPoint H a a0 v k z)

theorem rest_mass_actual_same_original_twist_zero_on_all_moving_harmonic_rays
    (H : ClassificationInput (M:=M) (S:=S)) (ψ : M→ℝ)
    (stat : ∀ y∈H.outside,∀ t : ℝ,ψ (H.flow.eval t y)=ψ y)
    (a : ℝ) (a0 : 0<a) (v : SpaceModel) (u : Ix4→SpaceModel→ℝ)
    (uC : ∀ i,Continuous (u i))
    {O V : Set SpaceTimeModel} {P : RestActualOriginalStationaryFields O}
    (A : RestActualSolvedHarmonicShear P V)
    (inv : ∀ z,normActualRestWholeHarmonicCoordinates u (A.inverseChart z)=z)
    (R C : ℝ) (α : ℝ) (α0 : 0<α)
    (price : ∀ y : SpaceModel,R<‖y‖→|ψ (H.selectedEnd.ι y)|≤C*‖y‖^(-α))
    (τ : ℝ) (x : ℝ→SpaceModel) (rad : ∀ᶠ r in atTop,‖x r‖=r) :
    Tendsto (fun r=>restMassActualOriginalHarmonicTwist H ψ a a0 v A.inverseChart (restTimeWrittenSlice τ (x r)))
      atTop (𝓝 0) := by
  let z := fun r=>(normOriginalRestActualFourFrame a a0 v).symm (A.inverseChart (restTimeWrittenSlice τ (x r)))
  let G := fun r=>normOriginalTailFrame.symm (z r)
  let ρ := fun r=>‖(G r).2‖
  let h := fun r=>restMassActualOriginalHarmonicTwist H ψ a a0 v A.inverseChart (restTimeWrittenSlice τ (x r))
  have rhoInf : Tendsto ρ atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨T,hT⟩ := rest_mass_actual_same_harmonic_inverse_raw_label_cofinal a a0 v u uC A inv b τ
    filter_upwards [eventually_gt_atTop T,rad] with r hr er
    have hR : T<‖x r‖ := by rwa [er]
    exact (hT (x r) hR).le
  have eFar : ∀ᶠ r in atTop,max H.R R<ρ r :=
    rhoInf.eventually (eventually_gt_atTop (max H.R R))
  have upper : Tendsto (fun r=>((a⁻¹)^2*C)*(ρ r)^(-α)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using (((_root_.tendsto_rpow_neg_atTop α0).comp rhoInf).const_mul ((a⁻¹)^2*C))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ upper
  filter_upwards [eFar] with r fr
  have yD : H.selectedEnd.ι (G r).2∈H.outside := by
    let k : H.FarLabel := ⟨(G r).2,(le_max_left _ _).trans_lt fr⟩
    have E := (H.actualTailCut k).val.property
    rw [H.actualTailCut_val] at E
    exact E
  have s := stat (H.selectedEnd.ι (G r).2) yD (G r).1
  change ‖h r-0‖≤_
  rw [sub_zero]
  change ‖(a⁻¹)^2*ψ (H.flow.eval (G r).1 (H.selectedEnd.ι (G r).2))‖≤_
  rw [s,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (price (G r).2 ((le_max_right _ _).trans_lt fr)) (sq_nonneg _)).trans_eq (by ring)

theorem rest_mass_actual_same_original_twist_produces_normalized_harmonic_scalar
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (e b : M→ℝ)
    (de : ∀ y∈H.outside,HasMFDerivAt STModel RModel e y (H.F y (H.T y)))
    (db : ∀ y∈H.outside,HasMFDerivAt STModel RModel b y (actualOrientedDual o H.g H.F y (H.T y)))
    (R C : ℝ) (C0 : 0≤C)
    (price : ∀ x : SpaceModel,R<‖x‖→
      ‖e (H.selectedEnd.ι x)‖≤C*‖x‖^(-H.selectedEnd.exponent/2:ℝ) ∧
      ‖b (H.selectedEnd.ι x)‖≤C*‖x‖^(-H.selectedEnd.exponent/2:ℝ))
    (a : ℝ) (a0 : 0<a) (v : SpaceModel) (u : Ix4→SpaceModel→ℝ)
    (uC : ∀ i,Continuous (u i))
    {O V : Set SpaceTimeModel} {P : RestActualOriginalStationaryFields O}
    (A : RestActualSolvedHarmonicShear P V)
    (inv : ∀ z,normActualRestWholeHarmonicCoordinates u (A.inverseChart z)=z) :
    ∃ ψ : M→ℝ,
      (∀ y∈H.outside,HasMFDerivAt STModel RModel ψ y (actualCorrectedTwistTwo H o e b y (H.T y))) ∧
      (∀ y∈H.outside,∀ t,ψ (H.flow.eval t y)=ψ y) ∧
      ∀ τ : ℝ,∀ x : ℝ→SpaceModel,(∀ᶠ r in atTop,‖x r‖=r) →
        Tendsto (fun r=>restMassActualOriginalHarmonicTwist H ψ a a0 v A.inverseChart (restTimeWrittenSlice τ (x r)))
          atTop (𝓝 0) := by
  obtain ⟨K,_,E,E0,old⟩ := actual_original_unshifted_twist_AF_price H o
  obtain ⟨R',_,C',_,ψ,Dψ,Sψ,Pψ⟩ :=
    actual_twist_normalizes_from_same_Killing_price H o e b de db R C C0 price K E E0.le old
  refine ⟨ψ,Dψ,Sψ,fun τ x rad=>?_⟩
  exact rest_mass_actual_same_original_twist_zero_on_all_moving_harmonic_rays H ψ Sψ a a0 v u uC A inv
    (max (2*R') (R'+1)) (originalPotentialPrice C' H.selectedEnd.exponent) H.selectedEnd.exponent
    H.selectedEnd.af.1 (fun y Y=>by simpa only [Real.norm_eq_abs] using Pψ y Y) τ x rad

#print axioms rest_mass_actual_same_original_twist_zero_on_all_moving_harmonic_rays
#print axioms rest_mass_actual_same_original_twist_produces_normalized_harmonic_scalar
end
end EMClassification.Tod3.RestHarmonic
