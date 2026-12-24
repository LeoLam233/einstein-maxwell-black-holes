import C30RTod5TheActualFixedComparisonHeightHasOneContinuousPhysicalAngleR3
import C30RLead14NativeFiniteOldPriceR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem c30rTod5_the_differential_of_the_same_fixed_comparison_clock_ignores_only_the_stationary_coordinate
    (w : SpaceModel→ℝ) (c : ℝ) (y : SpaceModel) (h : ℝ)
    (D : DifferentiableAt ℝ w y) :
    let π : SpaceTimeModel→L[ℝ]SpaceModel :=
      (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
    fderiv ℝ (c30rTod5TrueComparisonClock w c) (actualAxisRepack.symm (h,y))=
      axisRead 0-(fderiv ℝ w y).comp π := by
  intro π
  let z := actualAxisRepack.symm (h,y)
  have q : π z=y := by
    change (actualAxisRepack (actualAxisRepack.symm (h,y))).2=y
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have d : HasFDerivAt w (fderiv ℝ w y) (π z) := q.symm ▸ D.hasFDerivAt
  exact (((axisRead 0).hasFDerivAt.sub (d.comp z π.hasFDerivAt)).add_const c).fderiv

/-- Choose one actual affine vertical from the ORIGINAL temporal
metric, which remains timelike in the same widened sharp family.
Both the strict affine-vertical price and the fixed comparison
clock's future sign persist on one native spatial-parameter
room, at EVERY genuine stationary height in that room. In
particular one does not claim that the sharp stationary coordinate
itself is temporal, or control the variation of the graph's own
old stationary slope before the bad-height argument. -/
theorem c30rTod5_the_true_original_tilt_and_fixed_comparison_clock_control_the_whole_stationary_height_tube
    (g : Cov2) (G : ℝ→Cov2) (w : SpaceModel→ℝ) (c s : ℝ) (x : SpaceModel)
    (U : Set (ℝ×SpaceModel)) (V : Set SpaceModel) (Uo : IsOpen U) (Vo : IsOpen V)
    (atX : (s,x)∈U) (XV : x∈V) (uv : MapsTo Prod.snd U V)
    (wS : ContDiffOn ℝ 2 w V)
    (coef : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>G z.1 (actualAxisRepack.symm (0,z.2)) i j) U)
    (stat : ∀ z∈U,∀ h : ℝ,G z.1 (actualAxisRepack.symm (h,z.2))=G z.1 (actualAxisRepack.symm (0,z.2)))
    (orig : IsUnit (g (actualAxisRepack.symm (0,x))).det)
    (oldTime : ((g (actualAxisRepack.symm (0,x)))⁻¹) 0 0<0)
    (keep : ∀ z : SpaceTimeModel,
      chartB g (actualAxisRepack.symm (0,x)) z z<0→
      chartB (G s) (actualAxisRepack.symm (0,x)) z z<0)
    (orient : ∀ v : SpaceModel,
      chartB g (actualAxisRepack.symm (0,x)) (actualAxisRepack.symm (1,v))
        (actualAxisRepack.symm (1,v))<0 →
      0<fderiv ℝ (c30rTod5TrueComparisonClock w c) (actualAxisRepack.symm (0,x)) (actualAxisRepack.symm (1,v))) :
    ∃ (v : SpaceModel) (δ A : ℝ),0<δ∧0<A ∧ ∀ᶠ z in 𝓝 (s,x),z∈U∧∀ h : ℝ,
      let p := actualAxisRepack.symm (h,z.2)
      let W := actualAxisRepack.symm (1,v)
      chartB (G z.1) p W W≤ -δ^2 ∧
      0<fderiv ℝ (c30rTod5TrueComparisonClock w c) p W ∧
      ∀ i j,|G z.1 p i j|≤A := by
  let x₀ := actualAxisRepack.symm ((0:ℝ),x)
  obtain ⟨v,vp⟩ := c30rLead14_own_temporal_clock_chooses_one_genuine_constant_tilt g x₀ orig oldTime
  let W := actualAxisRepack.symm ((1:ℝ),v)
  let f := fun z : ℝ×SpaceModel=>chartB (G z.1) (actualAxisRepack.symm (0,z.2)) W W
  have f0 : f (s,x)<0 := keep W vp
  let δ := Real.sqrt (-f (s,x)/2)
  have a0 : 0< -f (s,x)/2 := by linarith only [f0]
  have δp : 0<δ := Real.sqrt_pos.mpr a0
  have δq : δ^2= -f (s,x)/2 := Real.sq_sqrt a0.le
  have fS : ContinuousAt f (s,x) := by
    change ContinuousAt (fun z : ℝ×SpaceModel=>chartB (G z.1) (actualAxisRepack.symm (0,z.2)) W W) (s,x)
    simp_rw [chartB_eval]
    have sum (A : Ix4→(ℝ×SpaceModel)→ℝ) (C : ∀ i,ContinuousAt (A i) (s,x))
        (S : Finset Ix4) : ContinuousAt (fun z=>∑ i∈S,A i z) (s,x) := by
      classical
      induction S using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using
          (continuousAt_const : ContinuousAt (fun _ : ℝ×SpaceModel=>(0:ℝ)) (s,x))
      | @insert i I ni IH =>
        simp only [Finset.sum_insert ni]
        exact (C i).add IH
    apply sum
    intro i
    apply sum
    intro j
    exact ((coef i j).contDiffAt (Uo.mem_nhds atX)).continuousAt.mul
      (continuousAt_const : ContinuousAt (fun _ : ℝ×SpaceModel=>W i*W j) (s,x))
  have trav : ∀ᶠ z in 𝓝 (s,x),f z< -δ^2 :=
    fS.tendsto.eventually (Iio_mem_nhds (by rw [δq]; linarith only [f0]))
  let A := 1+∑ i : Ix4,∑ j : Ix4,|G s x₀ i j|
  have A0 : 0<A := by dsimp only [A]; positivity
  have coeff : ∀ᶠ z in 𝓝 (s,x),∀ i j,|G z.1 (actualAxisRepack.symm (0,z.2)) i j|<A := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have B : |G s x₀ i j|≤∑ i : Ix4,∑ j : Ix4,|G s x₀ i j| :=
      (Finset.single_le_sum (fun l (_:l∈(Finset.univ : Finset Ix4))=>abs_nonneg (G s x₀ i l))
        (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k (_:k∈(Finset.univ : Finset Ix4))=>
        Finset.sum_nonneg (fun l (_:l∈(Finset.univ : Finset Ix4))=>abs_nonneg (G s x₀ k l)))
        (Finset.mem_univ i))
    exact ((coef i j).contDiffAt (Uo.mem_nhds atX)).continuousAt.abs.tendsto.eventually
      (Iio_mem_nhds (show |G s x₀ i j|<A by dsimp only [A]; linarith only [B]))
  let π : SpaceTimeModel→L[ℝ]SpaceModel :=
    (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
  let d := fun y : SpaceModel=>axisRead 0 W-(fderiv ℝ w y) (π W)
  have dC : ContinuousAt d x := by
    have fD : ContinuousAt (fderiv ℝ w) x :=
      ((wS.contDiffAt (Vo.mem_nhds XV)).fderiv_right (m:=1) (by norm_num)).continuousAt
    exact continuousAt_const.sub (fD.clm_apply continuousAt_const)
  have read (z : ℝ×SpaceModel) (Z : z∈U) (h : ℝ) :
      (fderiv ℝ (c30rTod5TrueComparisonClock w c) (actualAxisRepack.symm (h,z.2))) W=d z.2 := by
    have dd := (wS.contDiffAt (Vo.mem_nhds (uv Z))).differentiableAt (by norm_num)
    rw [c30rTod5_the_differential_of_the_same_fixed_comparison_clock_ignores_only_the_stationary_coordinate
      w c z.2 h dd] <;> rfl
  have dp : 0<d x := (read (s,x) atX 0) ▸ orient v vp
  have dpos : ∀ᶠ z : ℝ×SpaceModel in 𝓝 (s,x),0<d z.2 :=
    by
      have pT : Tendsto (Prod.snd : ℝ×SpaceModel→SpaceModel) (𝓝 (s,x)) (𝓝 x) :=
        continuous_snd.continuousAt
      have f : ∀ᶠ y in 𝓝 x,0<d y := dC.tendsto.eventually (Ioi_mem_nhds dp)
      exact pT.eventually f
  refine ⟨v,δ,A,δp,A0,?_⟩
  filter_upwards [Uo.eventually_mem atX,trav,coeff,dpos] with z Z T Q P
  refine ⟨Z,?_⟩
  intro h p W'
  have N : G z.1 p=G z.1 (actualAxisRepack.symm (0,z.2)) := stat z Z h
  refine ⟨?_,?_,?_⟩
  · change chartB (G z.1) p W W≤ -δ^2
    simp only [chartB_eval,N]
    exact T.le
  · change 0<fderiv ℝ (c30rTod5TrueComparisonClock w c) (actualAxisRepack.symm (h,z.2)) W
    rwa [read z Z h]
  · intro i j
    rw [N]
    exact (Q i j).le

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_differential_of_the_same_fixed_comparison_clock_ignores_only_the_stationary_coordinate
#print axioms EMClassification.Tod4.c30rTod5_the_true_original_tilt_and_fixed_comparison_clock_control_the_whole_stationary_height_tube
