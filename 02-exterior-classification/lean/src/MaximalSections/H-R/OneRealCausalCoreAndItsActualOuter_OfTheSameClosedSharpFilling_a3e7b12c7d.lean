import C30RTod5TheSameCompactPhysicalEndBandGivesItsEntireTwoWayNativeCommunicationBeforeAnySharpGraph
import C30RTod5TheActualSharpCoreAndRealSignedEndPathsAssembleOneFilledHeightBoundR4

namespace EMClassification.Tod4
open Set Function Matrix
open Tod3.StationaryRicci Tod3.StationaryTransform Tod3.SpinClifford Tod3.ChartCovariance Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {B I : Type*} [TopologicalSpace B] [Fintype I]
variable {Y:I→Type*}

set_option maxHeartbeats 0 in
/-- On the same actual filled double, the two genuine retained
original core copies and one unrotated outer radial line suffice.
All other material bands may rotate differently in the two
directions. The affine travel bound precedes the sharp parameter
and uses only these actual paths. -/
theorem c30rTod5_one_fixed_cofinal_filling_uses_its_same_original_two_core_copies_and_all_real_band_paths_to_pay_one_common_sharp_height_clock
    (A:ActualSpatialMetricAtlas B)(F:C30RTod5ActualSameFillingSharpFamily A)
    (δ:ℝ)(N:∀s:Icc δ (1:ℝ),C30RTod5PhysicalFutureAffineColumn A F s.val)
    (p₀ p₁:B)(K₀ K₁:Set B)(C:ℝ)
    (wait:∀s:Icc δ (1:ℝ),let G:=(F.nativeSharp s.val).metricAt 0 p₀
      let y:=A.chart p₀ p₀
      let z:=actualFillingNativeADMRead p₀ y
      let v:=actualAxisRepack.symm ((1:ℝ),(0:SpaceModel))
      let w:=actualAxisRepack.symm ((1:ℝ),(N s).v p₀ y)
      chartB G z v v<0 ∧ chartB G z v w<0)
    (core0:∀s:Icc δ (1:ℝ),∀x∈K₀,
      C30RTod5TrueSharpFilledTimelikeChain A F s.val (N s) (-C,p₀) (0,x) ∧
      C30RTod5TrueSharpFilledTimelikeChain A F s.val (N s) (0,x) (C,p₀))
    (core1:∀s:Icc δ (1:ℝ),∀x∈K₁,
      C30RTod5TrueSharpFilledTimelikeChain A F s.val (N s) (-C,p₁) (0,x) ∧
      C30RTod5TrueSharpFilledTimelikeChain A F s.val (N s) (0,x) (C,p₁))
    (D:∀i,ℝ×Y i→B)
    (cover:∀x,x∈K₀∪K₁ ∨ ∃ (i:I)(r:ℝ)(y:Y i),r∈Icc (0:ℝ) 1∧D i (r,y)=x)
    (front:∀i y,D i (0,y)∈K₀∪K₁)
    (t:I→ℝ)(tp:∀i,0<t i)
    (move:∀s:Icc δ (1:ℝ),∀(i:I)(y:Y i)(r:ℝ),r∈Icc (0:ℝ) 1→∃u v:Y i,
      C30RTod5TrueSharpFilledTimelikeChain A F s.val (N s) (-t i,D i (0,u)) (0,D i (r,y)) ∧
      C30RTod5TrueSharpFilledTimelikeChain A F s.val (N s) (0,D i (r,y)) (t i,D i (0,v)))
    (i₀:I)
    (outer:∀s:Icc δ (1:ℝ),
      C30RTod5TrueSharpFilledTimelikeChain A F s.val (N s) (0,p₀) (t i₀,p₁) ∧
      C30RTod5TrueSharpFilledTimelikeChain A F s.val (N s) (0,p₁) (t i₀,p₀)):
    ∃ B₀:ℝ,∀s:Icc δ (1:ℝ),∀x,
      C30RTod5TrueSharpFilledTimelikeChain A F s.val (N s) (-B₀,p₀) (0,x) ∧
      C30RTod5TrueSharpFilledTimelikeChain A F s.val (N s) (0,x) (B₀,p₀) := by
  classical
  let E:=∑i:I,t i
  have ep:0≤E:=Finset.sum_nonneg (fun i _=>(tp i).le)
  have ep' (i:I): t i≤E := Finset.single_le_sum (fun j _=>(tp j).le) (Finset.mem_univ i)
  refine ⟨C+t i₀+E,?_⟩
  intro s
  refine c30rTod5_the_same_two_core_and_actual_signed_end_paths_pay_a_whole_true_sharp_filling_clock_bound
    p₀ p₁ K₀ K₁ C (t i₀) E (tp i₀).le ep (wait s) (core0 s) (core1 s) (outer s).1 (outer s).2 ?_
  intro x
  rcases cover x with X|⟨i,r,y,hr,hy⟩
  · exact Or.inl X
  obtain ⟨u,v,go,come⟩:=move s i y r hr
  rw [hy] at go come
  exact Or.inr ⟨D i (0,u),D i (0,v),t i,t i,front i u,front i v,ep' i,ep' i,go,come⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_fixed_cofinal_filling_uses_its_same_original_two_core_copies_and_all_real_band_paths_to_pay_one_common_sharp_height_clock
