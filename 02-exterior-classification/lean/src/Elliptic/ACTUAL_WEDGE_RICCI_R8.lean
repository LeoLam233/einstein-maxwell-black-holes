import TOD4_ORTHO_WEDGE_STRESS_ALL_SLOTS_R6
import TOD4_ACTUAL_HODGE_EIGEN_WEDGE_R6
import TOD4_KOMAR_DENSITY_DIVERGENCE_R3
import TOD4_ACTUAL_EXTERIOR_ONE_R6

/-! C30R L2960–65 in the original physical metric, F and stationary
generator. The recentered orthonormal frame carries the same selected
orientation and leaves the stationary Killing field arbitrary. -/
namespace EMClassification.Tod4
open Set Filter Tod3.StationaryTransform
open scoped BigOperators Matrix Manifold Topology
noncomputable section

theorem ricciCovectorFromStress_pull (J g g' F F' : FourMatrix) (T : RealFrameSlots)
    (hg : IsUnit g.det) (hg' : IsUnit g'.det) (hJ : IsUnit J.det)
    (hm : g' = J.transpose*g*J) (hf : F' = J.transpose*F*J) :
    ricciCovectorFromStress (emStressPointMatrix g' F') T =
      J.transpose *ᵥ ricciCovectorFromStress (emStressPointMatrix g F) (J *ᵥ T) := by
  let B := emStressPointMatrix g F
  have hS : (emStressPointMatrix g' F').transpose = J.transpose*B.transpose*J := by
    rw [emStressPointMatrix_covariant g g' F F' J hg hg' hJ hm hf,Matrix.transpose_mul,
      Matrix.transpose_mul,Matrix.transpose_transpose]
    unfold B
    noncomm_ring
  unfold ricciCovectorFromStress
  rw [hS,← Matrix.mulVec_mulVec T (J.transpose*B.transpose) J,
    ← Matrix.mulVec_mulVec (J *ᵥ T) J.transpose B.transpose,Matrix.mulVec_smul]

theorem physicalMaxwellWedgeImag_in_frame
    (g F G J : FourMatrix) (s : ℝ) (T u v w : RealFrameSlots)
    (hs : s = 1 ∨ s = -1) (hJ : IsUnit J.det) (hm : g = J.transpose*ηLorentzFour*J)
    (hF : ∀ i j,F i j = -F j i) (hDual : G = physicalPointDual g F s) :
    frameMaxwellWedgeImag F G T u v w =
      signedStarOneEval g s (ricciCovectorFromStress (emStressPointMatrix g F) T) u v w := by
  obtain ⟨K,hK,hmK,hS⟩ := trueLorentz_frame_oriented g J s hs hJ hm
  let Q := K⁻¹
  let F₀ := Q.transpose*F*Q
  have hQK : Q*K=1 := Matrix.nonsing_inv_mul K hK
  have hQKt : K.transpose*Q.transpose=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose hQK
  have hForm : F=K.transpose*F₀*K := by
    calc
      _ = (K.transpose*Q.transpose)*F*(Q*K) := by rw [hQKt,hQK,one_mul,mul_one]
      _ = _ := by unfold F₀; noncomm_ring
  have hFt : F.transpose = -F := by
    ext i j
    exact hF j i
  have hF₀t : F₀.transpose = -F₀ := by
    unfold F₀
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hFt]
    noncomm_ring
  have hF₀ (i j : Ix4) : F₀ i j = -F₀ j i :=
    congrArg (fun A : FourMatrix => A j i) hF₀t
  have hη : ηLorentzFour.det < 0 := by rw [ηLorentzFour_det]; norm_num
  have hg : g.det < 0 := by
    rw [hmK]
    exact lorentzMetric_det_negative _ _ hη hK.ne_zero
  let E : Fin 3 → ℝ := ![F₀ 0 1,F₀ 0 2,F₀ 0 3]
  let B : Fin 3 → ℝ := ![F₀ 2 3,F₀ 3 1,F₀ 1 2]
  have hFflat : F₀=orthoEM2 E B := orthoEM2_general_skew F₀ hF₀
  let G₀ := orthoEM2 B (fun b => -E b)
  have hG0 : physicalPointDual ηLorentzFour F₀ 1 = G₀ := by
    rw [hFflat,actualHodge_flat_electric_magnetic,one_smul]
  have hG : G=K.transpose*G₀*K := by
    rw [hDual,physicalPointDual_covariant _ _ _ _ _ _ _ hs (Or.inl rfl) hη hg hmK hForm
      (by simpa only [mul_one] using hS),hG0]
  have hR := ricciCovectorFromStress_pull K ηLorentzFour g F₀ F T
    (isUnit_iff_ne_zero.mpr hη.ne) (isUnit_iff_ne_zero.mpr hg.ne) hK hmK hForm
  have hStar := actualSignedStarOne_covariant ηLorentzFour g K 1 s
    (ricciCovectorFromStress (emStressPointMatrix ηLorentzFour F₀) (K *ᵥ T))
    (ricciCovectorFromStress (emStressPointMatrix g F) T) u v w
    (Or.inl rfl) hs hη hg hmK hR (by simpa only [mul_one] using hS)
  calc
    _ = frameMaxwellWedgeImag F₀ G₀ (K *ᵥ T) (K *ᵥ u) (K *ᵥ v) (K *ᵥ w) := by
      conv_lhs => rw [hForm,hG]
      exact (frameMaxwellWedge_pull K F₀ G₀ T u v w).1
    _ = _ := by
      rw [hStar,hFflat]
      exact orthoMaxwell_wedge_all_vectors_actual E B (K *ᵥ T) (K *ᵥ u) (K *ᵥ v) (K *ᵥ w)

theorem physicalMaxwellWedgeImag_on_axes (T : RealFrameSlots) (F G : FourMatrix)
    (i j k : Ix4) :
    (complexOriginalWedge T F G i j k).im =
      frameMaxwellWedgeImag F G T (frameUnit i) (frameUnit j) (frameUnit k) := by
  rw [(actualMaxwellWedge_parts T F G i j k).2]
  simp only [frameMaxwellWedgeImag,frameWedge₁₂]
  simp only [frameTwoEval_axes]
  simp only [frameTwoEval_contraction,realPointWedge,realPointContraction]

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actualOriginalMaxwellWedge_reads_Ricci
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (p : M) (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target)
    (hd : (extChartAt STModel p).symm x ∈ H.outside) (i j k : Ix4) :
    let g := coordTensor H.g p
    let T := writtenGenerator H.flow p
    let F := coordTensor H.F p x
    let G := coordTensor (actualOrientedDual o H.g H.F) p x
    (complexOriginalWedge (fun a => T x a) F G i j k).im =
      o.sign p x * komarStarRicci g T x i j k := by
  let g := coordTensor H.g p
  let T := writtenGenerator H.flow p
  let F := coordTensor H.F p x
  let G := coordTensor (actualOrientedDual o H.g H.F) p x
  let s := o.sign p x
  have hG : G = physicalPointDual (g x) F s := by
    ext a b
    rw [physicalPointDual_eq_coord]
    exact actualOrientedDual_chart_receipt o H.g H.F H.lorentz p x hx hd a b
  obtain ⟨J,hJ,hm⟩ := actualWrittenLorentz_frame H.g H.lorentz p hx
  have hD : (g x).det < 0 := actualWritten_lorentz_det_negative H.g H.lorentz p hx
  have hRic (a : Ix4) :
      ricciCovectorFromStress (emStressPointMatrix (g x) F) (fun b => T x b) a =
        ∑ b : Ix4, T x b * ricci g x b a := by
    unfold ricciCovectorFromStress Matrix.mulVec dotProduct
    simp only [Pi.smul_apply,Matrix.transpose_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    change 2*(emStressPointMatrix (g x) ((coordTensor H.F p) x) b a*T x b) =
      T x b * ricci g x b a
    rw [emStressPointMatrix_is_actual,(H.equations p x hx).1 b a]
    ring
  change (complexOriginalWedge (fun a => T x a) F G i j k).im = _
  rw [physicalMaxwellWedgeImag_on_axes,
    physicalMaxwellWedgeImag_in_frame _ _ _ J s _ _ _ _ (o.sign_unit p x hx hd) hJ hm
      (fun a b => coordTensor_skew H.F H.F_alt p x a b) hG]
  change signedStarOneEval (g x) s (ricciCovectorFromStress _ _) (axisSlots i) (axisSlots j) (axisSlots k) = _
  let U : RealFrameSlots := fun a => ∑ b : Ix4, T x b * ricci g x b a
  have hU : ricciCovectorFromStress (emStressPointMatrix (g x) F) (fun b => T x b) = U :=
    funext hRic
  rw [actualSignedStarOne_axis,hU]
  have hK : komarStarRicci g T x i j k = Real.sqrt (-(g x).det) *
      ∑ a : Ix4, leviCivita a i j k * (((g x)⁻¹) *ᵥ U) a := by
    unfold komarStarRicci chartVolumeDensity
    rw [abs_of_neg hD]
    rfl
  change signedStarOneAxis (g x) s U i j k = s * komarStarRicci g T x i j k
  rw [hK]
  unfold signedStarOneAxis
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ricciCovectorFromStress_pull
#print axioms EMClassification.Tod4.physicalMaxwellWedgeImag_in_frame
#print axioms EMClassification.Tod4.actualOriginalMaxwellWedge_reads_Ricci
