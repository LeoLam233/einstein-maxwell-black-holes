import integration_tod3.StationaryActualGlobalThetaContraction

/-! C30R §§5–6. One end-normalized choice on the original DOC. The
primitive, its real curvature and the regularity test below are all
evaluated on the same old spacetime. The original Killing norm need not
be positive. No global primitive or zero period is used here. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci StationaryTransform Tod4
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)}

def C30RphysicalEndpoint (H : ClassificationInput (M:=M) (S:=S)) (a b : M→ℝ) (y : M) : ℝ :=
  (1+H.g y (H.T y) (H.T y)+(a y)^2+(b y)^2)/2

theorem c30rPhysicalChi_re_segment (Q : ActualNormalizedErnstPotentials H) (s : ℝ) (y : M) :
    (actualPhysicalChi H Q.a Q.b Q.ψ s y).re =
      s+(1-s)*C30RphysicalEndpoint H Q.a Q.b y := by
  simp [actualPhysicalChi,denominator,actualPhysicalErnst,C30RphysicalEndpoint,
    Complex.div_ofNat_re,Complex.mul_re,Complex.sub_re]
  <;> ring

/-- The cost is uniform in the full closed parameter interval. It can
also be used when f >= 1 provided the actual old electromagnetic fields
supply the missing margin. -/
theorem c30rPhysicalDenominator_interval_floor
    (Q : ActualNormalizedErnstPotentials H) (s : ℝ) (s0 : 0≤s) (s1 : s≤1) (y : M)
    (room : 0<C30RphysicalEndpoint H Q.a Q.b y) :
    let c := min 1 (C30RphysicalEndpoint H Q.a Q.b y)
    0<c ∧ c≤(actualPhysicalChi H Q.a Q.b Q.ψ s y).re ∧
      c^2≤actualPhysicalD H Q.a Q.b Q.ψ s y ∧ actualPhysicalChi H Q.a Q.b Q.ψ s y≠0 := by
  let A := C30RphysicalEndpoint H Q.a Q.b y
  let c := min 1 A
  let χ := actualPhysicalChi H Q.a Q.b Q.ψ s y
  have pc : 0<c := lt_min one_pos room
  have lo : c≤χ.re := by
    rw [show χ.re=s+(1-s)*A from c30rPhysicalChi_re_segment Q s y]
    have h₀ : 0≤s*(1-c) := mul_nonneg s0 (sub_nonneg.mpr (min_le_left ..))
    have h₁ : 0≤(1-s)*(A-c) := mul_nonneg (sub_nonneg.mpr s1) (sub_nonneg.mpr (min_le_right ..))
    nlinarith only [h₀,h₁]
  have sq : c*c≤χ.re*χ.re := mul_self_le_mul_self pc.le lo
  have floor : c^2≤Complex.normSq χ := by
    rw [Complex.normSq_apply]
    nlinarith only [sq,sq_nonneg χ.im]
  have nz : χ≠0 := by
    intro z
    have t := pc.trans_le lo
    rw [z] at t
    exact lt_irrefl 0 t
  exact ⟨pc,lo,floor,nz⟩

theorem c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one
    (Q : ActualNormalizedErnstPotentials H) (y : M)
    (room : -(H.g y (H.T y) (H.T y))<1) :
    0<C30RphysicalEndpoint H Q.a Q.b y := by
  unfold C30RphysicalEndpoint
  nlinarith only [room,sq_nonneg (Q.a y),sq_nonneg (Q.b y)]

theorem ActualAffinePhysicalBox.c30rPhysicalChi_read {p : H.outside}
    (W : ActualAffinePhysicalBox H p) (Q : ActualNormalizedErnstPotentials H) (s : ℝ)
    (x : SpaceTimeModel) (hx : x∈W.dom) :
    registeredChiParameter (originalU (W.originalErnst Q.a Q.b Q.ψ)) x s=
      actualPhysicalChi H Q.a Q.b Q.ψ s (W.read x).val := by
  unfold registeredChiParameter originalU actualPhysicalChi
  rw [W.ernst_reads_global Q.a Q.b Q.ψ x hx]

/-- No choice of a new normalized field, a new chart, or a new
potential is allowed as the parameter varies. The prescribed primitive
is required only on this one box and uses the physical old curvature. -/
theorem c30rOriginalActionAllPrescribed
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃ Q : ActualNormalizedErnstPotentials H,
      (∀ s p, HasMFDerivAt STModel RModel (actualPhysicalD H Q.a Q.b Q.ψ s) (p:H.outside).val
         (actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s p.val (H.T p.val))) ∧
      (∀ s p z, z∈(extChartAt STModel p).target →
        (extChartAt STModel p).symm z∈H.outside → ∀ i j k : Ix4,
        exteriorDerivative (coordTensor (actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s) p) z i j k=0) ∧
      ∀ p:H.outside,∃ W:ActualAffinePhysicalBox H p,
        (∀ x∈W.dom,0<Q.o.sign p.val (W.coordinates x)*(actualChartJacobian W.coordinates x).det) ∧
        Nonempty (ActualBoxActionFamily W Q.a Q.b Q.ψ) ∧
        ∀ s,0≤s → s≤1 → ∀ w:SpaceTimeModel→V4,
          (∀ i,ContDiffOn ℝ ∞ (fun y=>w y i) W.dom) →
          (∀ y∈W.dom,w y 0=1-actualPhysicalD H Q.a Q.b Q.ψ s (W.read y).val) →
          (∀ y∈W.dom, dOne (dChartOne (fun z=>realToComplexSlot (w z)) y)=
             registeredPrimitiveTheta (originalU (W.originalErnst Q.a Q.b Q.ψ))
               (W.originalCorrected Q.a Q.b) s y) →
          let U := originalU (W.originalErnst Q.a Q.b Q.ψ)
          let t := Real.arccos s
          let g' := registeredAngleMetric W.metric U (fun _=>w) t
          let P₁ := registeredAngleFirst U (W.originalPhi Q.a Q.b) W.originalMaxwell
            (W.originalCorrected Q.a Q.b) (fun _=>w) t
          let P₂ := registeredAngleSecond U (W.originalCorrected Q.a Q.b) (fun _=>w) t
          Real.cos t=s ∧ Real.sin t=Real.sqrt (1-s^2) ∧
          (∀ i j,translationInvariantOn (eAxis 0) (fun y=>g' y i j) W.dom) ∧
          (∀ i j,translationInvariantOn (eAxis 0) (fun y=>P₁ y i j) W.dom) ∧
          (∀ i j,translationInvariantOn (eAxis 0) (fun y=>P₂ y i j) W.dom) ∧
          (∀ x∈W.dom, ∀ i j, W.pullOriginal (actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s) x i j=
            (registeredPrimitiveTheta U (W.originalCorrected Q.a Q.b) s x i j).re) ∧
          ∀ x∈W.dom, actualPhysicalChi H Q.a Q.b Q.ψ s (W.read x).val≠0 →
            (∃ J:R4,IsUnit J.det ∧ g' x=J.transpose*ηLorentzFour*J) ∧
            ActualRotationAt W.metric (W.originalErnst Q.a Q.b Q.ψ) (W.originalPhi Q.a Q.b)
              W.originalMaxwell (W.originalCorrected Q.a Q.b) (fun _=>w) t x := by
  obtain ⟨Q⟩ := actual_normalized_Ernst_potentials_from_original_input H
  refine ⟨Q,Q.physicalTheta_contracts_to_dD,?_,?_⟩
  · intro s p z hz hd i j k
    exact Q.physicalTheta_closed_in_original_charts s p z hz hd i j k
  intro p
  obtain ⟨W,O,C,P⟩ := Q.local_physical_action p
  refine ⟨W,O,P,?_⟩
  intro s hs h1 w ws wt wc U t g' P₁ P₂
  have norm (y : SpaceTimeModel) (hy : y∈W.dom) :
      w y 0=1-(registeredAngleDenPoly U).eval y s := by
    rw [actual_registered_den_poly_eval, W.c30rPhysicalChi_read Q s y hy]
    exact wt y hy
  obtain ⟨ang,root,mg,mf,mh,equations⟩ := actual_classification_c30r_local_action
    W.dom W.metric (W.originalErnst Q.a Q.b Q.ψ) (W.originalPhi Q.a Q.b) W.originalMaxwell
    (W.originalCorrected Q.a Q.b) C (W.originalPhi_stationary Q.a Q.b Q.aFlow Q.bFlow)
    W.originalMaxwell_stationary s hs h1 w ws norm wc
  refine ⟨ang,root,mg,mf,mh,fun x hx i j=>W.physicalTheta_reads_registered Q.o O Q.a Q.b Q.ψ s x hx i j,?_⟩
  intro x hx h
  exact equations x hx (fun zero=>h ((W.c30rPhysicalChi_read Q s x hx).symm.trans zero))

#print axioms c30rPhysicalDenominator_interval_floor
#print axioms c30rOriginalActionAllPrescribed
end
end EMClassification.Tod3.ChartCovariance
