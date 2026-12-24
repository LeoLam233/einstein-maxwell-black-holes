import TOD2_FORWARD_KN_ACTUAL_THE_SAME_PHYSICAL_METRIC_AND_COMPLEX_FARADAY_REGISTER_IN_EVERY_MASS_NORMALIZED_ROUND_TANGENT_SLOT_M32

/-! C30R, rotating equality case. Read the forward transformed
cylinder, its auxiliary primitive, and its two real Maxwell fields on
the actual four-chart. Reversing the rotation now gives the original
metric and its dimensionful complex field and the public conclusion;
neither the inverse formulas nor a target tensor equality are inputs. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Inverse KNConverse KNParameters ConverseGlue RestHarmonic ChartCovariance Tod4
open StationaryTransform StationaryRicci EMClassification.StationaryRotation
open scoped Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4300000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

structure KnActualForwardRoundSliceAt (g:Cov2) (V Φ:E→ℂ) (F B:E→Two) (w:ℝ→E→Inverse.V4)
    (x:E) (N r a θ φ β:ℝ) : Prop where
  potential : V x=knU r a (Real.cos θ)
  charge : Φ x=(β:ℂ)*V x
  primitive : ∀v,actualRoundWrittenPrimitive (w (Real.pi/2) x) v=
    v 0-Dscale r a (Real.cos θ)*(v 0+PairedGeometry.dot3 ((-a) • actualRoundAngularPhi θ φ)
      (v 2 • actualRoundAngularTheta θ φ+v 3 • actualRoundAngularPhi θ φ))
  cylinder : ∀v q,frameTwoEval (registeredAngleMetric g V w (Real.pi/2) x) v q=
    -N^2*v 0*q 0+(v 1/N)*(q 1/N)+PairedGeometry.dot3 (actualRoundCylAngularVelocity a θ φ v)
      (actualRoundCylAngularVelocity a θ φ q)
  firstDual : IsWrittenSelfDual (registeredAngleMetric g V w (Real.pi/2))
    (registeredAngleFirst V Φ F B w (Real.pi/2)) x
  secondDual : IsWrittenSelfDual (registeredAngleMetric g V w (Real.pi/2))
    (registeredAngleSecond V B w (Real.pi/2)) x
  firstReal : readRealTwo (registeredAngleFirst V Φ F B w (Real.pi/2)) x=0
  secondReal : readRealTwo (registeredAngleSecond V B w (Real.pi/2)) x=actualKNSeedElectricTwo

theorem kn_actual_original_round_forward_cylinder_readings_on_the_true_coordinate_legs_produce_every_public_branch_datum
    (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside) (α γ:ℝ)
    (time:NormalizesAtEnd H α) (m a β d:ℝ) (mp:0<m) (a0:0≤a) (d0:0≤d) (unit:d^2+a^2+β^2=1):
    let p:=knActualRoundParameters m a β d mp a0 unit
    let P:=p.toPhysicalConverse
    let h:=knActualQToShiftedCartesian P
    let e:=actualRecoveryUnrotateTensor H.F (actualOrientedDual o H.g H.F) (Real.cos γ) (-Real.sin γ)
    let b:=actualRecoveryUnrotateTensor H.F (actualOrientedDual o H.g H.F) (Real.sin γ) (Real.cos γ)
    ∀C:ChartDiffeo H.outside (knActualShiftedFourCartesianOpen P:Set E),
      (∀x∈H.outside,mfderiv STModel STModel C.toFun x (α • H.T x)=eAxis 0)→
      let Y:=fun z:E=>C.invFun (h z)
      let L:=fun z:E=>((mfderiv STModel STModel C.invFun (h z)):E→L[ℝ]E).comp (fderiv ℝ h z)
      let K:=fun z:E=>fun v:Inverse.V4=>L z (knActualNativeLatitudeVelocityFromUnitPolar m (knActualPositiveLatRadius (axisRead 2 z)) v)
      let g:=fun z:E=>knActualOriginalUnitRoundPhysicalMetricMatrix (K z) m (H.g (Y z))
      let F:=fun z:E=>knActualOriginalUnitRoundPhysicalTwoMatrix (K z) m (e (Y z)) (b (Y z))
      ∀(V Φ:E→ℂ) (B:E→Two) (w:ℝ→E→Inverse.V4),
        (∀z:knActualNativeQRoom (knExteriorOpenRadial P),
          let r:=axisRead 1 z.val/m
          KnActualForwardRoundSliceAt g V Φ F B w z.val (Real.sqrt ((r-1)^2-d^2)) r a
            (Real.arccos (-(axisRead 2 z.val))) (axisRead 3 z.val) β) →
        MatchesElectricKNAt H p α γ ∧ ExteriorClassificationConclusion H := by
  intro p P h e b C gen Y L K g F V Φ B w source
  apply kn_actual_dimensionally_and_dually_normalized_source_inverse_on_round_polar_legs_proves_the_entire_published_conclusion H o α γ time m a β d mp a0 d0 unit C gen
  intro z
  dsimp only
  let r:=axisRead 1 z.val/m
  let θ:=Real.arccos (-(axisRead 2 z.val))
  let s:=knActualPositiveLatRadius (axisRead 2 z.val)
  let N:=Real.sqrt ((r-1)^2-d^2)
  obtain ⟨rp,dp,_,_⟩:=kn_actual_original_mass_unit_and_actual_nonpolar_inverse_recover_both_dimensional_writes m a β d γ mp a0 d0 unit z 0 0
  have np:0<N:=Real.sqrt_pos.mpr dp
  have N2:N^2=(r-1)^2-d^2:=Real.sq_sqrt dp.le
  obtain ⟨sp,_,sinθ,_⟩:=kn_actual_positive_written_latitude_gives_the_original_round_polar_point_and_every_true_angular_vector
    (axisRead 2 z.val) (axisRead 3 z.val) z.property.2
  have pos:0<Real.sin θ:=sinθ.symm ▸ sp
  have S0:=source z
  intro v q
  obtain ⟨mg,mf,_⟩:=actual_round_original_ur_rank_metric_Maxwell g V Φ F B w z.val N r a θ (axisRead 3 z.val) β np rp pos S0.potential S0.charge S0.primitive S0.cylinder S0.firstDual S0.secondDual S0.firstReal S0.secondReal v q
  obtain ⟨rg,rf⟩:=kn_actual_same_real_physical_tensors_register_in_all_original_round_vectors m s (L z.val) (H.g (Y z.val)) (e (Y z.val)) (b (Y z.val)) v q
  rw [N2] at mg
  rw [S0.potential] at mf
  refine ⟨rg.symm.trans mg,?_,?_⟩
  · exact congrArg Complex.re (rf.symm.trans mf)
  · exact congrArg Complex.im (rf.symm.trans mf)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_original_round_forward_cylinder_readings_on_the_true_coordinate_legs_produce_every_public_branch_datum
