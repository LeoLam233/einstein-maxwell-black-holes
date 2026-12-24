import C30RTod5TheOriginalRawSharpTensorOccupiesItsOwnPositiveSideInEachPhysicalSwitchRoomR4
import TOD4_HORIZONTAL_SHARP_INVERSE_R3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {M U : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U] [ChartedSpace SpaceModel U] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}

/-- The actual inverse-time entry of the unmodified sharp tensor is
exactly the original inverse-time entry plus the literal rank
correction, after removing its own strictly positive Ernst factor.
The two clocks are the same physical original matched time, not
two unrelated time normalizations. -/
theorem c30rTod5_the_original_sharp_end_reads_its_own_exact_inverse_time_correction
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (z : SpaceTimeModel) (Z : c30rInsideSource H p z)
    (s : ℝ) (S : s∈Icc (0:ℝ) 1)
    (hf : c30rOriginalF H (c30rSourceRoom D p z)<1) :
    let x := c30rSourceRoom D p z
    let f := c30rOriginalF H x
    let A := c30rSharpFactor Q s x
    let G := c30rGSharpFromOriginal D Q p s z
    0<A ∧ (s,z)∈c30rTod5ActualOpenRawSharpRoom D Q p ∧
      A*(G⁻¹) 0 0=((c30rSourceMetric D p z)⁻¹) 0 0+sharpC (c30rSourceLambda s) f := by
  intro x f A G
  let g := c30rSourceMetric D p z
  let lamS := c30rSourceLambda s
  obtain ⟨L0,L1⟩ := c30rLambda_price s S
  obtain ⟨pos,_⟩ := sharp_parameters_positive lamS f L0 L1 hf
  have a : 0<A := (c30rGlobalSharpPrices Q s S x hf).1
  have norm : sharpNorm g stationTime=f := c30rSourceMetricClock D p z Z
  have read : c30rSourceMetric D p z 0 0= -(f) := by
    change H.g x (mfderiv STModel STModel (c30rSourceRoom D p) z (eAxis 0))
      (mfderiv STModel STModel (c30rSourceRoom D p) z (eAxis 0))= -f
    rw [c30rSourceClockIsOriginal D p z Z]
    exact (neg_neg _).symm
  have below : 0<actualPhysicalD H Q.a Q.b Q.ψ s x := by
    have f0 := c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q x hf
    have r := c30rPhysicalDenominator_interval_floor Q s S.1 S.2 x f0
    exact (sq_pos_of_pos r.1).trans_le r.2.2.1
  have gn : g.det<0 := by
    have g₁ : c30rGSharpFromOriginal D Q p 1 z=g := by
      ext i j
      rw [c30rEveryChartReadsSameSharpGlobalTensor D Q p 1 z Z i j,c30rSharpIdentityAtOriginalParameter]
      rfl
    have gd := (c30rTod5_same_raw_original_chart_receives_its_true_sharp_Lorentz_data_before_any_local_graph
      D Q p 1 (by norm_num) z Z (Or.inl rfl)).1
    rwa [g₁] at gd
  have raw : G=horizontalSharpMetric g stationTime lamS A := rfl
  have sym : g.transpose=g := c30rSourceMetricSym D p z
  have q : sharpQ lamS (sharpNorm g stationTime)≠0 := by rw [norm]; exact pos.ne'
  refine ⟨a,⟨Z,by linarith only [S.1],?_,?_⟩,?_⟩
  · change 0<1+lamS*c30rSourceMetric D p z 0 0
    rw [read,mul_neg,←sub_eq_add_neg]
    exact pos
  · rwa [c30rDataRealDEqualsOriginal D Q p s z Z]
  · have inv := congrArg (fun B : R4=>B 0 0)
      (horizontalSharp_scaled_inverse g stationTime lamS A (isUnit_iff_ne_zero.mpr gn.ne) sym a.ne' q)
    rw [norm] at inv
    simpa only [raw,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,rankTerm_slot,stationTime,
      ite_true,if_pos rfl,mul_one] using inv

/-- At all sufficiently deep original end comparison levels the
raw sharp tensor is temporal, uniformly on the selected positive
closed parameter band. For the AF end the exact gap is the square
of 1 minus the largest allowed rank parameter. For either inner
end, its own old comparison lapse goes to zero and overwhelms the
bounded rank correction. This does not assert uniform AF
temporality as the lower parameter approaches zero. -/
theorem c30rTod5_the_real_AF_and_inner_annuli_pay_the_sharp_clock_sign_from_their_own_original_scalar_prices
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (z : SpaceTimeModel) (Z : c30rInsideSource H p z)
    (s : ℝ) (S : s∈Icc (0:ℝ) 1)
    (hf : c30rOriginalF H (c30rSourceRoom D p z)<1) :
    let f := c30rOriginalF H (c30rSourceRoom D p z)
    let b := ((c30rSourceMetric D p z)⁻¹) 0 0
    ((∃ lamTop : ℝ,c30rSourceLambda s≤lamTop ∧ lamTop<1 ∧
        1-(1-lamTop)^2/4≤f ∧ b≤ -1+(1-lamTop)^2/4) ∨
      (∃ C : ℝ,0≤C ∧ -C≤f ∧ b≤ -(3+C)))→
    (s,z)∈c30rTod5ActualOpenRawSharpRoom D Q p ∧
      ((c30rGSharpFromOriginal D Q p s z)⁻¹) 0 0<0 := by
  intro f b reg
  obtain ⟨a,C,E⟩ := c30rTod5_the_original_sharp_end_reads_its_own_exact_inverse_time_correction D Q p z Z s S hf
  let l := c30rSourceLambda s
  obtain ⟨l0,l1⟩ := c30rLambda_price s S
  have L0 : 0≤l := l0
  have L1 : l≤1 := l1
  have L2 : l^2≤1 := by nlinarith only [mul_nonneg L0 (sub_nonneg.mpr L1),L1]
  have bound : b+sharpC l f<0 := by
    rcases reg with ⟨u,lu,u1,ff,bb⟩|⟨C,C0,ff,bb⟩
    · let e := (1-u)^2/4
      have e0 : 0≤e := div_nonneg (sq_nonneg _) (by norm_num)
      have U : 0<1-u := sub_pos.mpr u1
      have le : (1-u)^2≤(1-l)^2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr lu) (show 0≤(1-u)+(1-l) by linarith only [U,L1])]
      have lc : l^2*f≥l^2*(1-e) :=
        mul_le_mul_of_nonneg_left ff (sq_nonneg _)
      have r : l^2*e≤e := mul_le_of_le_one_left e0 L2
      have c : sharpC l f≤1-(1-l)^2+e := by
        unfold sharpC
        nlinarith only [lc,r]
      have E : e=(1-u)^2/4 := rfl
      have pos : 0<(1-u)^2 := sq_pos_of_pos U
      linarith only [bb,c,le,E,pos]
    · have lc : l^2 * (-C)≤l^2*f := mul_le_mul_of_nonneg_left ff (sq_nonneg _)
      have D : l^2*C≤C := mul_le_of_le_one_left C0 L2
      have c : sharpC l f≤2+C := by
        unfold sharpC
        nlinarith only [lc,D,L1]
      linarith only [bb,c]
  exact ⟨C,neg_of_mul_neg_right (E.trans_lt bound) a.le⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_original_sharp_end_reads_its_own_exact_inverse_time_correction
#print axioms EMClassification.Tod4.c30rTod5_the_real_AF_and_inner_annuli_pay_the_sharp_clock_sign_from_their_own_original_scalar_prices
