import C30RSeatHorizontalGraphGerms

namespace EMClassification.Tod4
open Set Filter Function Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

theorem c30rLambda_price (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : c30rSourceLambda s∈Icc (0:ℝ) 1 := by
  unfold c30rSourceLambda
  have p : 0<1+s := by linarith only [hs.1]
  refine ⟨div_nonneg (sub_nonneg.mpr hs.2) p.le,(div_le_iff₀ p).mpr ?_⟩
  linarith only [hs.1]

theorem c30rPhysicalLUniformFloor (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : OrbitSpace H.flow H.outside) (z : SpaceTimeModel) :
    let y := c30rSourceRoom D p z
    let f := -H.g y (H.T y) (H.T y)
    let b := min 1 (C30RphysicalEndpoint H Q.a Q.b y)
    f<1 →
    0<b^2/max 1 (1-f) ∧ ∀ s∈Icc (0:ℝ) 1,0<1-c30rSourceLambda s*f ∧
      b^2/max 1 (1-f)≤c30rSourceL D Q p s z := by
  intro y f b hf
  have room := c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q y hf
  have bp : 0<b := lt_min one_pos room
  let m := max 1 (1-f)
  have mp : 0<m := one_pos.trans_le (le_max_left _ _)
  refine ⟨div_pos (sq_pos_of_pos bp) mp,?_⟩
  intro s hs
  let l := c30rSourceLambda s
  obtain ⟨l0,l1⟩ := c30rLambda_price s hs
  have qp : 0<1-l*f := (sharp_parameters_positive l f l0 l1 hf).1
  have top : 1-l*f≤m := by
    by_cases h : 0≤f
    · exact le_trans (by nlinarith [mul_nonneg l0 h]) (le_max_left _ _)
    · have lf := mul_nonneg (sub_nonneg.mpr l1) (neg_nonneg.mpr (le_of_not_ge h))
      exact le_trans (by nlinarith only [lf]) (le_max_right _ _)
  have low := (c30rPhysicalDenominator_interval_floor Q s hs.1 hs.2 y room).2.2.1
  change b^2≤actualPhysicalD H Q.a Q.b Q.ψ s y at low
  refine ⟨qp,?_⟩
  change b^2/m≤actualPhysicalD H Q.a Q.b Q.ψ s y/(1-l*f)
  apply (div_le_div_iff₀ mp qp).mpr
  exact (mul_le_mul_of_nonneg_left top (sq_nonneg b)).trans (mul_le_mul_of_nonneg_right low mp.le)

theorem c30rSourceRoomFlow (D : RestActualOriginalPhysicalEndReceipt H τ) (p : OrbitSpace H.flow H.outside)
    (z : SpaceTimeModel) (t : ℝ) : c30rSourceRoom D p (z+t • eAxis 0)=H.flow.eval t (c30rSourceRoom D p z) := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  have h := actual_affineProduct_stationary_parameter H D.product.symm D.flow p 0 z t
  simpa only [c30rSourceRoom,actualAffineProductRead,zero_add,Equiv.symm_symm] using h

theorem c30rSourceRoomSmooth (D : RestActualOriginalPhysicalEndReceipt H τ) (p : OrbitSpace H.flow H.outside)
    (z : SpaceTimeModel) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    (actualAxisRepack z).2∈(extChartAt CutModel p).target → ContMDiffAt STModel STModel ∞ (c30rSourceRoom D p) z := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ (OrbitSpace H.flow H.outside) := H.actualOrbitIsManifold
  let A := (fun y:SpaceTimeModel=>(actualAxisRepack y).2) ⁻¹' (extChartAt CutModel p).target
  have ao : IsOpen A := (isOpen_extChartAt_target p).preimage (continuous_snd.comp actualAxisRepack.continuous)
  intro hz
  have rd : ContMDiffOn STModel STModel ∞ (actualAffineProductRead D.product.symm p 0) A :=
    actual_affineProduct_read_smooth D.product.symm D.productSmooth p 0 A (fun _ h=>h)
  have sm := ((contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn rd).contMDiffAt (ao.mem_nhds hz)
  change ContMDiffAt STModel STModel ∞ (fun y : SpaceTimeModel=>(D.product ((actualAxisRepack y).1,(extChartAt CutModel p).symm (actualAxisRepack y).2)).val) z
  simpa only [actualAffineProductRead,Function.comp_def,zero_add,Equiv.symm_symm] using sm

#print axioms c30rPhysicalLUniformFloor
#print axioms c30rSourceRoomFlow
#print axioms c30rSourceRoomSmooth
end
end EMClassification.Tod4
