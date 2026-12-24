import C30RTod5TheOriginalPhysicalEndClocksCanStartAtTheirOwnLateDepthAndMatchTheSameHarmonicReceiptR2

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {θ : ℝ}

/-- The stationary saturation in the typed matching book is literally
that of the original orbit projection. No change of clock or original
orbit representative is introduced when entering it. -/
theorem c30rTod5_the_original_physical_end_saturation_is_independent_of_which_original_affine_product_writes_the_same_orbit
    (D : RestActualOriginalPhysicalEndReceipt H θ) (U : Set (OrbitSpace H.flow H.outside))
    (p : H.actualOutsideOpen) :
    p.val∈c30rTod5ActualPhysicalSaturation D U ↔ H.actualOrbitProjection p∈U := by
  let x := D.product.symm p
  have q : H.actualOrbitProjection p=x.2 := by
    have h := D.orbit x.1 x.2
    rwa [Prod.mk.eta,D.product.apply_symm_apply] at h
  rw [q]
  constructor
  · rintro ⟨w,W,pw⟩
    have E : w=p := Subtype.ext pw
    subst w
    exact W
  · intro W
    exact ⟨p,W,rfl⟩

/-- Install the real local original clock and depth germs in the one
global matching roster. The end is an open subset of the original
orbit space; the estimates are checked at every point of its actual
spacetime saturation, including arbitrary stationary translates. -/
def c30rTod5_actual_deep_end_clock_of_its_true_orbit_local_germs
    (D : RestActualOriginalPhysicalEndReceipt H θ)
    (U : Set (OrbitSpace H.flow H.outside)) (depth : OrbitSpace H.flow H.outside→ℝ)
    (t ℓ : M→ℝ) (c k : ℝ) (cp:0<c) (kp:0<k)
    (depthRead : ∀ p : H.actualOutsideOpen,H.actualOrbitProjection p∈U→ℓ p.val=depth (H.actualOrbitProjection p))
    (aff : ∀ (p : H.actualOutsideOpen),H.actualOrbitProjection p∈U→∀ s : ℝ,t (H.flow.eval s p.val)=s+t p.val)
    (germ : ∀ (p : H.actualOutsideOpen),H.actualOrbitProjection p∈U→
      ContMDiffAt STModel RModel ∞ t p.val ∧ ContMDiffAt STModel RModel ∞ ℓ p.val ∧
      (∀ v : TVec p.val,FutureCausal H.g H.timeDirection p.val v→
        0<actualStationaryRealTangent (mfderiv STModel RModel t p.val v)) ∧
      ∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        let T := fderiv ℝ (actualGraphWriteOwnEndClock p.val L t) 0
        let R := fderiv ℝ (actualGraphWriteOwnEndClock p.val L ℓ) 0
        Metric.ball T (c*‖T‖)⊆H.actualGraphOwnScaledTemporalCone p.val L ∧ ‖R‖≤k*‖T‖) :
    C30RTod5ActualDeepEndClock D U depth where
  t := t
  ell := ℓ
  tS := by
    rintro _ ⟨p,P,rfl⟩
    exact (germ p ((c30rTod5_the_original_physical_end_saturation_is_independent_of_which_original_affine_product_writes_the_same_orbit D U p).mp ⟨p,P,rfl⟩)).1.contMDiffWithinAt
  ellS := by
    rintro _ ⟨p,P,rfl⟩
    exact (germ p ((c30rTod5_the_original_physical_end_saturation_is_independent_of_which_original_affine_product_writes_the_same_orbit D U p).mp ⟨p,P,rfl⟩)).2.1.contMDiffWithinAt
  readEll p P := by
    have q : H.actualOrbitProjection p=(D.product.symm p).2 := by
      have h := D.orbit (D.product.symm p).1 (D.product.symm p).2
      rwa [Prod.mk.eta,D.product.apply_symm_apply] at h
    exact (depthRead p (q.symm ▸ P)).trans (congrArg depth q)
  affine p P := aff p ((c30rTod5_the_original_physical_end_saturation_is_independent_of_which_original_affine_product_writes_the_same_orbit D U p).mp ⟨p,P,rfl⟩)
  future := by
    rintro _ ⟨p,P,rfl⟩
    exact (germ p ((c30rTod5_the_original_physical_end_saturation_is_independent_of_which_original_affine_product_writes_the_same_orbit D U p).mp ⟨p,P,rfl⟩)).2.2.1
  c := c
  k := k
  cp := cp
  kp := kp
  frame := by
    rintro _ ⟨p,P,rfl⟩
    exact (germ p ((c30rTod5_the_original_physical_end_saturation_is_independent_of_which_original_affine_product_writes_the_same_orbit D U p).mp ⟨p,P,rfl⟩)).2.2.2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_physical_end_saturation_is_independent_of_which_original_affine_product_writes_the_same_orbit
#print axioms EMClassification.Tod4.c30rTod5_actual_deep_end_clock_of_its_true_orbit_local_germs
