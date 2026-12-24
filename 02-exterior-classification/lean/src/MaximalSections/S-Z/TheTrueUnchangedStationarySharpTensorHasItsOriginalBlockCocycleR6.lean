import C30RSeatHorizontalGlobalTensor
import C30RSeatHorizontalSourceClock
import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_TIME_BLOCK_R2
import integration_tod3.SpinActualSpatialJacobianPiola

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

def c30rTod5StationaryLiftOfOriginalSpatialChange (f : SpaceModel→SpaceModel)
    (z : SpaceTimeModel) : SpaceTimeModel :=
  actualAxisRepack.symm ((actualAxisRepack z).1,f (actualAxisRepack z).2)

private theorem c30rTod5_original_spatial_axis_is_the_same_stationary_product_column (i : Ix3) :
    actualAxisRepack (eAxis i.succ)=(0,endUnitAxis i) := by
  apply Prod.ext
  · change (if (0:Ix4)=i.succ then (1:ℝ) else 0)=0
    simp [Ne.symm (Fin.succ_ne_zero i)]
  · ext k
    simp [actualAxisRepack,actualAxisRepackLinear,eAxis,endUnitAxis,eq_comm]

/-- A stationary overlap fixes the one genuine clock. Its physical
four written columns are the time unit and the true original
spatial change, not an independently supplied GL(4) matrix. -/
theorem c30rTod5_the_original_stationary_spatial_change_has_its_exact_time_block_jacobian
    (f : SpaceModel→SpaceModel) (z : SpaceTimeModel)
    (fd : DifferentiableAt ℝ f (actualAxisRepack z).2) :
    DifferentiableAt ℝ (c30rTod5StationaryLiftOfOriginalSpatialChange f) z ∧
    actualChartJacobian (c30rTod5StationaryLiftOfOriginalSpatialChange f) z=
      actualFillingStationaryBlock (actualSpatialJacobian f (actualAxisRepack z).2) := by
  let R := actualAxisRepack
  let F := c30rTod5StationaryLiftOfOriginalSpatialChange f
  let A := fderiv ℝ f (R z).2
  let B := (ContinuousLinearMap.fst ℝ ℝ SpaceModel).prod (A.comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel))
  have sb : HasFDerivAt (fun p : ℝ×SpaceModel=>(p.1,f p.2)) B (R z) :=
    (hasFDerivAt_fst (p:=R z)).prodMk (fd.hasFDerivAt.comp (R z) (hasFDerivAt_snd (p:=R z)))
  have hF : HasFDerivAt F (R.symm.toContinuousLinearMap.comp (B.comp R.toContinuousLinearMap)) z :=
    R.symm.toContinuousLinearMap.hasFDerivAt.comp z (sb.comp z R.toContinuousLinearMap.hasFDerivAt)
  have wr (u : SpaceTimeModel) : R (fderiv ℝ F z u)=((R u).1,A (R u).2) := by
    rw [hF.fderiv]
    change R (R.symm ((R u).1,A (R u).2))=_
    exact R.apply_symm_apply _
  have t : fderiv ℝ F z (eAxis 0)=eAxis 0 := by
    apply R.injective
    rw [wr,actual_axisRepack_axis0,map_zero]
  have h (i : Ix3) : R (fderiv ℝ F z (eAxis i.succ))=(0,A (endUnitAxis i)) := by
    rw [wr,c30rTod5_original_spatial_axis_is_the_same_stationary_product_column]
  refine ⟨hF.differentiableAt,?_⟩
  ext k i
  rw [actual_axis_jacobian F z hF.differentiableAt]
  cases i using Fin.cases with
  | zero =>
    rw [t]
    cases k using Fin.cases <;> simp [actualFillingStationaryBlock,eAxis]
  | succ i =>
    cases k using Fin.cases with
    | zero => exact congrArg Prod.fst (h i)
    | succ k =>
      have m := congrArg (fun u : ℝ×SpaceModel=>u.2 k) (h i)
      change (fderiv ℝ F z (eAxis i.succ)) k.succ=(A (endUnitAxis i)) k at m
      exact m.trans (actual_spatial_transfer_axis A k i).symm

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- In two original orbit charts, the same original time and same
ambient Einstein–Maxwell field pay exactly the same sharp metric.
This is the unchanged physical portion of the filled family,
including actual zero-time values, for every parameter at once. -/
theorem c30rTod5_the_same_original_stationary_sharp_metric_glues_on_each_actual_quotient_chart_overlap
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p q : C30RBase H) (s : ℝ) (z : SpaceTimeModel)
    (inP : c30rInsideSource H p z) :
    letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
    let e := extChartAt CutModel p
    let f := extChartAt CutModel q
    let Φ := fun x : SpaceModel=>f (e.symm x)
    let o := (actualAxisRepack z).2
    e.symm o∈f.source→
    let F := c30rTod5StationaryLiftOfOriginalSpatialChange Φ
    let J := actualFillingStationaryBlock (actualSpatialJacobian Φ o)
    c30rGSharpFromOriginal D Q p s z=
      J.transpose*c30rGSharpFromOriginal D Q q s (F z)*J := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
  intro e f Φ o inQ F J
  have src : o∈e.target := inP
  have hs : ContMDiffAt CutModel CutModel ∞ e.symm o :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds src)
  have ht : ContMDiffAt CutModel CutModel ∞ f (e.symm o) :=
    contMDiffAt_extChartAt' (by simpa only [f,extChartAt_source] using inQ)
  have cd : DifferentiableAt ℝ Φ o :=
    (contMDiffAt_iff_contDiffAt.mp (ht.comp o hs)).differentiableAt (by simp)
  obtain ⟨Fd,JF⟩ := c30rTod5_the_original_stationary_spatial_change_has_its_exact_time_block_jacobian Φ z cd
  have Jread : actualChartJacobian F z=J := JF
  have fQ : c30rInsideSource H q (F z) := by
    change (actualAxisRepack (actualAxisRepack.symm ((actualAxisRepack z).1,Φ o))).2∈f.target
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact f.map_source inQ
  let U := c30rSourceRoom D p
  let V := c30rSourceRoom D q
  have gg : U=ᶠ[𝓝 z](V∘F) := by
    have cz : ContinuousAt (fun y : SpaceTimeModel=>(actualAxisRepack y).2) z :=
      (continuous_snd.comp actualAxisRepack.continuous).continuousAt
    have hc : ContinuousAt (fun x : SpaceModel=>e.symm x) ((actualAxisRepack z).2) := hs.continuousAt
    have E : ContinuousAt (fun y : SpaceTimeModel=>e.symm (actualAxisRepack y).2) z := by
      exact hc.comp (g := fun y : SpaceModel=>e.symm y)
        (f := fun y : SpaceTimeModel=>(actualAxisRepack y).2) cz
    filter_upwards [E.tendsto.eventually ((isOpen_extChartAt_source q).mem_nhds inQ)] with y hy
    have hx : e.symm (actualAxisRepack y).2∈f.source := hy
    change (D.product ((actualAxisRepack y).1,e.symm (actualAxisRepack y).2)).val=
      (D.product ((actualAxisRepack (actualAxisRepack.symm ((actualAxisRepack y).1,Φ (actualAxisRepack y).2))).1,
        f.symm (actualAxisRepack (actualAxisRepack.symm ((actualAxisRepack y).1,Φ (actualAxisRepack y).2))).2)).val
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change _=(D.product ((actualAxisRepack y).1,f.symm (f (e.symm (actualAxisRepack y).2)))).val
    rw [f.left_inv hx]
  have vD := (c30rSourceRoomSmooth D q (F z) fQ).mdifferentiableAt (by simp)
  have dU := gg.mfderiv_eq (I:=STModel) (I':=STModel)
  rw [mfderiv_comp z vD Fd.mdifferentiableAt,mfderiv_eq_fderiv] at dU
  let X := V (F z)
  let G : SpaceTimeModel→L[ℝ] SpaceTimeModel→L[ℝ] ℝ := c30rGlobalSharpTensor Q s X
  let Vd : SpaceTimeModel→L[ℝ] SpaceTimeModel := mfderiv STModel STModel V (F z)
  let Ud : SpaceTimeModel→L[ℝ] SpaceTimeModel := mfderiv STModel STModel U z
  have point : U z=X := gg.eq_of_nhds
  have col (i : Ix4) : Ud (eAxis i)=∑ a : Ix4,J a i • Vd (eAxis a) := by
    have r : Ud (eAxis i)=Vd ((fderiv ℝ F z (eAxis i))) :=
      DFunLike.congr_fun dU (eAxis i)
    rw [r,←sum_smul_eAxis (fderiv ℝ F z (eAxis i)),map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul,←Jread,actual_axis_jacobian F z Fd]
  ext i j
  rw [c30rEveryChartReadsSameSharpGlobalTensor D Q p s z inP i j]
  change (fun x : M=> c30rGlobalSharpTensor Q s x (Ud (eAxis i)) (Ud (eAxis j))) (U z)=
    (J.transpose*c30rGSharpFromOriginal D Q q s (F z)*J) i j
  have phys (a b : Ix4) : c30rGSharpFromOriginal D Q q s (F z) a b=G (Vd (eAxis a)) (Vd (eAxis b)) :=
    c30rEveryChartReadsSameSharpGlobalTensor D Q q s (F z) fQ a b
  refine (congrArg (fun x : M=>c30rGlobalSharpTensor Q s x (Ud (eAxis i)) (Ud (eAxis j))) point).trans ?_
  change G (Ud (eAxis i)) (Ud (eAxis j))=_
  rw [col i,col j]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,phys,
    Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_original_stationary_sharp_metric_glues_on_each_actual_quotient_chart_overlap
