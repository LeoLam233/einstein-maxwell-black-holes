import C30RSeatHorizontalTrueCoefficients
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

theorem c30rStationaryBaseEventReallyZero (D : RestActualOriginalPhysicalEndReceipt H τ) (p:C30RBase H) :
    c30rSourceRoom D p (c30rBaseOrigin H p)=(D.product (0,p)).val := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  exact c30rSourceRoom_reads_graph_event D p (fun _=>0)

theorem c30rOldKillingScalarContinuous (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H) :
    Continuous (c30rOldKillingNormAtBase D) := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  apply continuous_iff_continuousAt.mpr
  intro p
  let e:=extChartAt CutModel p
  let z:=fun q:C30RBase H=>c30rHeightPoint (fun _=>0) (e q)
  have hcont : ContinuousAt z p :=
    actualAxisRepack.symm.continuous.continuousAt.comp (continuousAt_const.prodMk ((continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))))
  have hz : c30rInsideSource H p (z p) := c30rBaseOrigin_inside H p
  let read := fun v:C30ROldData=> -(v.1 0 0)
  have cr : Continuous read := by unfold read; fun_prop
  have old := (cr.continuousAt.comp (c30rOldDataDifferentiable D Q p (z p) hz).continuousAt).comp hcont
  apply old.congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source (I:=CutModel) p)] with q hq
  have hs : c30rInsideSource H p (z q) := by
    change (actualAxisRepack (c30rHeightPoint (fun _=>0) (e q))).2∈e.target
    rw [c30rHeightPoint_spatial];exact e.map_source hq
  let r:=c30rSourceRoom D p (z q)
  have E : r=(D.product (0,q)).val := by
    change (D.product ((actualAxisRepack (actualAxisRepack.symm (0,e q))).1,e.symm (actualAxisRepack (actualAxisRepack.symm (0,e q))).2)).val=_
    simp only [ContinuousLinearEquiv.apply_symm_apply,e.left_inv hq]
  have C:=c30rSourceClockIsOriginal D p (z q) hs
  change -(H.g (c30rSourceRoom D q (c30rBaseOrigin H q)) _ _) = -(H.g r (mfderiv STModel STModel (c30rSourceRoom D p) (z q) (eAxis 0)) (mfderiv STModel STModel (c30rSourceRoom D p) (z q) (eAxis 0)))
  rw [C,c30rStationaryBaseEventReallyZero]
  change -H.g (D.product (0,q)).val _ _= -H.g r (H.T r) (H.T r)
  rw [E]

def c30rCompLower (f:ℝ) : ℝ := (min 1 ((1-f)/2))^2/max 1 (1-f)

theorem c30rTrueCompactSharpFactorFloor (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (K:Set (C30RBase H)) (kc:IsCompact K) (hf:∀p∈K,c30rOldKillingNormAtBase D p<1) :
    ∃ ε>0,∀ p∈K,∀ s∈Icc (0:ℝ) 1,∀ u:C30RBase H→ℝ,ε≤(c30rPhysicalReadout D Q s u p).2.1 := by
  by_cases kn:K.Nonempty
  · have fp (p:C30RBase H) (hp:p∈K) : 0<c30rCompLower (c30rOldKillingNormAtBase D p) := by
      unfold c30rCompLower
      exact div_pos (sq_pos_of_pos (lt_min one_pos (div_pos (sub_pos.mpr (hf p hp)) (by norm_num)))) (one_pos.trans_le (le_max_left _ _))
    have cf : Continuous c30rCompLower := by
      unfold c30rCompLower;fun_prop (disch:=intro z; exact (one_pos.trans_le (le_max_left _ _)).ne')
    obtain ⟨p,hp,mi⟩ := kc.exists_isMinOn kn (cf.comp (c30rOldKillingScalarContinuous D Q)).continuousOn
    refine ⟨_,fp p hp,?_⟩
    intro q hq s hs u
    apply (mi hq).trans
    let z:=c30rBaseOrigin H q
    let y:=c30rSourceRoom D q z
    let f:=c30rOldKillingNormAtBase D q
    let c:=min 1 ((1-f)/2)
    let b:=min 1 (C30RphysicalEndpoint H Q.a Q.b y)
    have fd : f<1 := hf q hq
    have ca : 0<c := lt_min one_pos (div_pos (sub_pos.mpr fd) (by norm_num))
    have up : (1-f)/2≤C30RphysicalEndpoint H Q.a Q.b y := by
      change (1- -H.g y (H.T y) (H.T y))/2≤(1+H.g y (H.T y) (H.T y)+Q.a y^2+Q.b y^2)/2
      nlinarith only [sq_nonneg (Q.a y),sq_nonneg (Q.b y)]
    have cb : c≤b := min_le_min_left _ up
    have lower := ((c30rPhysicalLUniformFloor D Q q z fd).2 s hs).2
    have L : (c30rPhysicalReadout D Q s u q).2.1=c30rSourceL D Q q s z := congrArg (fun a:ℝ×ℝ×ℝ=>a.2.1) (c30rFixedBaseClockFreeReadout D Q q s u)
    rw [L]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ ca.le cb 2) (zero_le_one.trans (le_max_left _ _))).trans lower
  · refine ⟨1,one_pos,fun p hp=>?_⟩
    exact (kn ⟨p,hp⟩).elim

#print axioms c30rOldKillingScalarContinuous
#print axioms c30rTrueCompactSharpFactorFloor
end
end EMClassification.Tod4
