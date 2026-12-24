import TOD4_FIXED_CHART_STATIONARY_HODGE_R2
import TOD4_ACTUAL_TWIST_MAXWELL_R3

/-! The §2 local twist in a fixed true oriented chart. No theorem
about the global DOC orientation, quotient topology or primitive
is used to produce this local identity. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped BigOperators Matrix Manifold Topology
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem trueWrittenKillingTwo_local_matrix_pull
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target) :
    ∀ᶠ t : ℝ in 𝓝 0,
      let V := writtenGenerator H.flow p
      let B := writtenKillingTwo (coordTensor H.g p) V
      let W := chartWrittenFlow H.flow p
      let J := fluxTransferMatrix (fderiv ℝ (fun y : SpaceTimeModel => W (t,y)) x)
      B x = J.transpose*B (W (t,x))*J := by
  let e := extChartAt STModel p
  let K := actualExteriorOne (fun y => H.g y (H.T y))
  let B := writtenKillingTwo (coordTensor H.g p) (writtenGenerator H.flow p)
  have hφ : ContinuousAt (fun t : ℝ => H.flow.eval t (e.symm x)) 0 :=
    (H.flow_smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hQ : H.flow.eval 0 (e.symm x) ∈ e.source := by rw [H.flow.zero]; exact e.map_target hx
  filter_upwards [hφ.eventually ((isOpen_extChartAt_source p).mem_nhds hQ)] with t ht
  let P := fun z : SpaceTimeModel => chartWrittenFlow H.flow p (t,z)
  let J := fluxTransferMatrix (fderiv ℝ P x)
  have hP : P x ∈ e.target := e.map_source ht
  have hRead (z : SpaceTimeModel) (hz : z ∈ e.target) : coordTensor K p z = B z := by
    ext a b
    exact actualKillingTwo_is_exteriorOne H p z hz a b
  change B x = J.transpose*B (P x)*J
  rw [←hRead x hx,←hRead (P x) hP]
  ext a b
  rw [fluxTransferMatrix_pair,←chartB_axes (coordTensor K p) x a b,
    actualOriginalKillingTwo_readBilinear H p x (eAxis a) (eAxis b) hx,
    actualOriginalKillingTwo_readBilinear H p (P x) (fderiv ℝ P x (eAxis a)) (fderiv ℝ P x (eAxis b)) hP]
  exact (originalKillingTwo_stationary_written_axes H p t x hx ht a b).symm

theorem trueWrittenKomar_fixedSign
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target) (s : ℝ) (hs : s=1 ∨ s = -1) (i j k : Ix4) :
    let G := coordTensor H.g p
    let V := writtenGenerator H.flow p
    let K := writtenKillingTwo G V
    exteriorDerivative (writtenFixedHodge G K s) x i j k = s*(2*komarStarRicci G V x i j k) := by
  have h := actualOriginalKomar_unsigned_chart H p x hx i j k
  rcases hs with rfl | rfl
  · have he (G B : Cov2) : writtenFixedHodge G B 1 = hodgeTwo G B := by
      funext y i j
      exact one_mul _
    dsimp only
    rw [he,one_mul]
    exact h
  · simp only [writtenFixedHodge,neg_mul,one_mul,exteriorDerivative,chartPartial,
      fderiv_fun_neg,neg_apply] at h ⊢
    linarith only [h]

theorem actualWrittenMaxwellWedge_reads_Ricci_fixed_sign
    (H : ClassificationInput (M:=M) (S:=S))
    (p : M) (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target)
    (s : ℝ) (hs : s=1 ∨ s = -1) (i j k : Ix4) :
    let g := coordTensor H.g p
    let T := writtenGenerator H.flow p
    let F := coordTensor H.F p x
    let G := writtenFixedHodge (coordTensor H.g p) (coordTensor H.F p) s x
    (complexOriginalWedge (fun a => T x a) F G i j k).im =
      s * komarStarRicci g T x i j k := by
  let g := coordTensor H.g p
  let T := writtenGenerator H.flow p
  let F := coordTensor H.F p x
  let G := writtenFixedHodge (coordTensor H.g p) (coordTensor H.F p) s x
  have hG : G = physicalPointDual (g x) F s :=
    writtenFixedHodge_eq_physical g (coordTensor H.F p) s x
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
    physicalMaxwellWedgeImag_in_frame _ _ _ J s _ _ _ _ hs hJ hm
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


theorem actualWrittenTwist_d_same_Maxwell_fixed_sign
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target)
    (s : ℝ) (hs : s=1 ∨ s = -1) (i j : Ix4) :
    let g := coordTensor H.g p
    let V := writtenGenerator H.flow p
    let X := fun y a => V y a
    let F := coordTensor H.F p
    let G := writtenFixedHodge g F s
    let L := writtenFixedHodge g (writtenKillingTwo g V) s
    dOne (contractTwo X L) x i j =
      4*(contractTwo X F x i * contractTwo X G x j -
        contractTwo X F x j * contractTwo X G x i) := by
  let g := coordTensor H.g p
  let V := writtenGenerator H.flow p
  let X := fun y a => V y a
  let F := coordTensor H.F p
  let G := writtenFixedHodge g F s
  let K := writtenKillingTwo g V
  let L := writtenFixedHodge g K s
  have hK : MetricJetAt K x := actualOriginalKillingTwo_metricJet H p x hx
  have hL : MetricJetAt L x := writtenFixedHodge_metricJet H.g K H.g_smooth H.lorentz p x hx s hK
  have hLie : lieTwo X L x i j = 0 :=
    writtenFixedHodge_inherits_lie_zero H K p x hx s hs hK (trueWrittenKillingTwo_local_matrix_pull H p x hx) i j
  have dX (a : Ix4) : DifferentiableAt ℝ (fun y => X y a) x :=
    (axisRead a).differentiableAt.comp x ((H.norm_original_true_written_killing p hx).1.differentiableAt (by decide))
  have hX (k : Ix4) : exteriorDerivative L x k i j =
      2*(complexOriginalWedge (X x) (F x) (G x) k i j).im := by
    rw [trueWrittenKomar_fixedSign H p x hx s hs k i j,
      actualWrittenMaxwellWedge_reads_Ricci_fixed_sign H p x hx s hs k i j]
    ring
  have hComp : (∑ k : Ix4, X x k*exteriorDerivative L x k i j) =
      2*(∑ k : Ix4,X x k*(complexOriginalWedge (X x) (F x) (G x) k i j).im) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hX k]
    ring
  change dOne (contractTwo X L) x i j = _
  rw [cartanTwo X L x i j dX hL (writtenFixedHodge_skew g K s),hLie,hComp,zero_sub]
  rw [pointWedge_contraction_actual (X x) (F x) (G x)
    (coordTensor_skew H.F H.F_alt p x) (writtenFixedHodge_skew g F s x) i j]
  change -(2 * (-2*(contractTwo X F x i*contractTwo X G x j -
    contractTwo X F x j*contractTwo X G x i))) = _
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.trueWrittenKillingTwo_local_matrix_pull
#print axioms EMClassification.Tod4.trueWrittenKomar_fixedSign
#print axioms EMClassification.Tod4.actualWrittenMaxwellWedge_reads_Ricci_fixed_sign
#print axioms EMClassification.Tod4.actualWrittenTwist_d_same_Maxwell_fixed_sign