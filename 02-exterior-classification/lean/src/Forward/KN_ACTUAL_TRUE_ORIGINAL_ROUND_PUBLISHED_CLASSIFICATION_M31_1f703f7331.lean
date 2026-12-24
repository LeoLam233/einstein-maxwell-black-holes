import TOD2_FORWARD_KN_ACTUAL_THE_TRULY_NORMALIZED_TWO_FORM_AND_METRIC_RETURN_THE_DIMENSIONFUL_NATIVE_Q_AXES_WITHOUT_EXTERNAL_FIELD_ALIGNMENT_M30
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_METRIC_AND_FIELD_ON_THE_ROUND_LATITUDE_CHART_SUFFICE_FOR_THE_ENTIRE_PUBLIC_MATCH_M29
import TOD2_FORWARD_KN_ACTUAL_ANY_GENUINE_KERR_NEWMAN_IDENTIFICATION_ALONE_YIELDS_THE_ENTIRE_PUBLISHED_FORWARD_CLASSIFICATION_M26
import integration_tod3.RecoveryActualPredevelopmentInversePhaseIsTheOriginalPhysicalMaxwellTensor

/-! The round inverse's original fields directly imply the public
classification. The mass and electromagnetic phase are undone on
the original metric and oriented physical tensor; both input vector
legs are the real inverse coordinate derivative, not a supplied
model-matching frame. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Inverse KNConverse KNParameters ConverseGlue RestHarmonic ChartCovariance Tod4
open scoped Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

def knActualNativeLatitudeVelocityFromUnitPolar (m s:ℝ) (v:V4):E:=
  WithLp.toLp 2 ![m*v 0,m*v 1,s*v 2,v 3]

theorem kn_actual_original_latitude_coordinate_axes_are_exactly_the_unit_polar_velocity_pullback
    (m s:ℝ) (mp:0<m) (sp:0<s) (v:E):
    knActualNativeLatitudeVelocityFromUnitPolar m s (knActualUndoMassPolarVelocity m (knActualOriginalRoundLatitudePolarVelocity s v))=v := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change m*(v 0/m)=v 0
    field_simp
  · change m*(v 1/m)=v 1
    field_simp
  · change s*(v 2/s)=v 2
    field_simp
  · rfl

theorem kn_actual_dimensionally_and_dually_normalized_source_inverse_on_round_polar_legs_proves_the_entire_published_conclusion
    (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside) (α γ:ℝ) (time:NormalizesAtEnd H α)
    (m a β d:ℝ) (mp:0<m) (a0:0≤a) (d0:0≤d) (unit:d^2+a^2+β^2=1):
    let p:=knActualRoundParameters m a β d mp a0 unit
    let P:=p.toPhysicalConverse
    let U:=knActualShiftedFourCartesianOpen P
    let h:=knActualQToShiftedCartesian P
    let E₀:=actualRecoveryUnrotateTensor H.F (actualOrientedDual o H.g H.F) (Real.cos γ) (-Real.sin γ)
    let G₀:=actualRecoveryUnrotateTensor H.F (actualOrientedDual o H.g H.F) (Real.sin γ) (Real.cos γ)
    ∀C:ChartDiffeo H.outside (U:Set E),
      (∀x∈H.outside,mfderiv STModel STModel C.toFun x (α • H.T x)=eAxis 0)→
      (∀z:knActualNativeQRoom (knExteriorOpenRadial P),
        let r:=axisRead 1 z.val/m
        let q:=axisRead 2 z.val
        let θ:=Real.arccos (-q)
        let s:=knActualPositiveLatRadius q
        let y:=C.invFun (h z.val)
        let K:=fun v:V4=>mfderiv STModel STModel C.invFun (h z.val) (fderiv ℝ h z.val (knActualNativeLatitudeVelocityFromUnitPolar m s v))
        ∀v w:V4,
          let Z:=(β:ℂ)*(knU r a (Real.cos θ))^2*knWedges r a (Real.sin θ) v w
          (m⁻¹)^2*H.g y (K v) (K w)=knMetric ((r-1)^2-d^2) r a (Real.cos θ) (Real.sin θ) v w ∧
            m⁻¹*E₀ y (K v) (K w)=Z.re ∧ m⁻¹*G₀ y (K v) (K w)=Z.im)→
      MatchesElectricKNAt H p α γ ∧ ExteriorClassificationConclusion H := by
  intro p P U h E₀ G₀ C gen inverse
  have mm:MatchesElectricKNAt H p α γ:=by
    apply kn_actual_nonpolar_round_inverse_of_the_original_metric_and_original_Maxwell_field_gives_global_published_matching H p α γ rfl time C gen
    intro z
    let q:=axisRead 2 z.val
    let s:=knActualPositiveLatRadius q
    let θ:=Real.arccos (-q)
    let r:=axisRead 1 z.val/m
    let y:=C.invFun (h z.val)
    let Δ:=(r-1)^2-d^2
    let UJ:=fun v:E=>mfderiv STModel STModel C.invFun (h z.val) (fderiv ℝ h z.val v)
    let K:=fun v:V4=>UJ (knActualNativeLatitudeVelocityFromUnitPolar m s v)
    let V:Ix4→V4:=fun i=>knActualUndoMassPolarVelocity m (knActualOriginalRoundLatitudePolarVelocity s (eAxis i))
    let Z:=fun i j=>(β:ℂ)*(knU r a (Real.cos θ))^2*knWedges r a (Real.sin θ) (V i) (V j)
    have sp:0<s:=(kn_original_positive_latitude_radius_and_unit q 0 z.property.2).1
    have dx:DifferentiableAt ℝ h z.val:=(kn_actual_Q_Cartesian_transition_smooth_at_original_nonpole P z.val z.property.2).differentiableAt (by simp)
    have KJ (i:Ix4):K (V i)=UJ (eAxis i):=congrArg UJ (kn_actual_original_latitude_coordinate_axes_are_exactly_the_unit_polar_velocity_pullback m s mp sp (eAxis i))
    have source (B:MetricField M) (i j:Ix4):actualCoordinatePull h (restMassActualNativeSpacetimeTensorPull C.invFun B) z.val i j=
        B y (K (V i)) (K (V j)):=by
      let g:=restMassActualNativeSpacetimeTensorPull C.invFun B
      calc
        _=chartB (actualCoordinatePull h g) z.val (eAxis i) (eAxis j):=(chartB_axes _ z.val i j).symm
        _=chartB g (h z.val) (fderiv ℝ h z.val (eAxis i)) (fderiv ℝ h z.val (eAxis j)):=
          actual_coordinate_pull_reads_same_true_bilinear h g z.val dx (eAxis i) (eAxis j)
        _=B y (UJ (eAxis i)) (UJ (eAxis j)):=
          kn_actual_native_exterior_matrix_pull_evaluates_the_same_original_tensor_on_every_vector C.invFun B (h z.val) _ _
        _=B y (K (V i)) (K (V j)):=by rw [KJ,KJ]
    have hy:y∈H.outside:=by
      apply C.mapsInv
      rw [show h z.val=_ from (kn_actual_dimensionful_cartesian_metric_and_signed_Maxwell_pencil_have_exact_latitude_coordinate_pulls P 0 0 z).1]
      exact (knActualCartesianWrite P (knActualNativeQProductMap (knExteriorOpenRadial P) z)).property
    have unrot:= (actual_recovery_every_phase_of_the_original_Maxwell_field_comes_with_its_true_global_dual H o γ).2 y hy
    have both (i j:Ix4):
        actualCoordinatePull h (restMassActualNativeSpacetimeTensorPull C.invFun H.g) z.val i j=actualKNWrittenMetric P z.val i j ∧
          actualCoordinatePull h (restMassActualNativeSpacetimeTensorPull C.invFun H.F) z.val i j=knActualExplicitQFaraday P.spin
            (p.electric*Real.cos γ) (p.electric*Real.sin γ) z.val i j:=by
      obtain ⟨g,e,b⟩:=inverse z (V i) (V j)
      change (m⁻¹)^2*H.g y (K (V i)) (K (V j))=knMetric Δ r a (Real.cos θ) (Real.sin θ) (V i) (V j) at g
      change m⁻¹*E₀ y (K (V i)) (K (V j))=(Z i j).re at e
      change m⁻¹*G₀ y (K (V i)) (K (V j))=(Z i j).im at b
      obtain ⟨_,_,mg,mf⟩:=kn_actual_original_mass_unit_and_actual_nonpolar_inverse_recover_both_dimensional_writes m a β d γ mp a0 d0 unit z i j
      rw [source,source]
      constructor
      · rw [←mg,←g]
        field_simp
      · rw [←mf,show H.F y (K (V i)) (K (V j))=_ from unrot (K (V i)) (K (V j))]
        change Real.cos γ*(E₀ y (K (V i)) (K (V j)))+Real.sin γ*(G₀ y (K (V i)) (K (V j)))=
          m*(Real.cos γ*(Z i j).re+Real.sin γ*(Z i j).im)
        rw [←e,←b]
        field_simp
    exact ⟨Matrix.ext (fun i j=>(both i j).1),Matrix.ext (fun i j=>(both i j).2)⟩
  exact ⟨mm,p.kn_actual_every_genuine_Kerr_Newman_identification_proves_the_entire_original_exterior_classification H α γ mm⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_dimensionally_and_dually_normalized_source_inverse_on_round_polar_legs_proves_the_entire_published_conclusion
