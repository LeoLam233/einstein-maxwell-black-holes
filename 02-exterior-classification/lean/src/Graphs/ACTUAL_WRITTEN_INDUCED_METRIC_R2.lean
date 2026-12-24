import TOD2_NORM_INTRINSIC_SPLIT_R3
import TOD4_GRAPH_PHYSICAL_ANGLE_R2
import integration_tod3.StationaryActualTimeChartBasis

/-! The actual maximal-section spatial metric as a true pullback
by the stationary graph, with a proof of positivity on its own
tangent space when the supplied genuine normal is timelike. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.ChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section

def actualStationaryGraphWrittenInclusion (u : SpaceModel→ℝ) (x : SpaceModel) : SpaceTimeModel :=
  actualAxisRepack.symm (u x,x)

def actualStationaryGraphWrittenMetric (G : Cov2) (u : SpaceModel→ℝ) : SpatialCov2 :=
  fun x i j=>immersionMetric G (actualStationaryGraphWrittenInclusion u) x (endUnitAxis i) (endUnitAxis j)

theorem actualStationaryGraph_written_tangent
    (u : SpaceModel→ℝ) (x a : SpaceModel) (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ (actualStationaryGraphWrittenInclusion u) x a=
      actualAxisRepack.symm (fderiv ℝ u x a,a) := by
  let id : SpaceModel→L[ℝ]SpaceModel := ContinuousLinearMap.id ℝ _
  let A := (fderiv ℝ u x).prod id
  let J := actualAxisRepack.symm.toContinuousLinearMap
  have d : HasFDerivAt (fun y=> (u y,y)) A x :=
    hu.hasFDerivAt.prodMk id.hasFDerivAt
  have d' : HasFDerivAt (actualStationaryGraphWrittenInclusion u) (J.comp A) x :=
    J.hasFDerivAt.comp x d
  rw [d'.fderiv]
  rfl

theorem actualStationaryGraph_written_tangent_injective
    (u : SpaceModel→ℝ) (x : SpaceModel) (hu : DifferentiableAt ℝ u x) :
    Injective (fderiv ℝ (actualStationaryGraphWrittenInclusion u) x) := by
  intro a b E
  rw [actualStationaryGraph_written_tangent u x a hu,
    actualStationaryGraph_written_tangent u x b hu] at E
  exact congrArg Prod.snd (actualAxisRepack.symm.injective E)

theorem actualGraph_minkowski_orthogonal_to_unit_timelike_positive
    (n v : SpaceTimeModel) (hn : graphMinkowskiPair n n= -1)
    (hV : graphMinkowskiPair n v=0) (hv : v≠0) :
    0<graphMinkowskiPair v v := by
  let A := ∑ i : Ix3,(n i.succ)^2
  let B := ∑ i : Ix3,(v i.succ)^2
  have hA : A=(n 0)^2-1 := by
    have T : -(n 0)^2+A= -1 := by simpa only [graphMinkowskiPair,A,pow_two] using hn
    linarith only [T]
  have n₀ : 0<(n 0)^2 := by
    have a : 0≤A := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    linarith only [hA,a]
  have b₀ : 0≤B := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have ortho : (∑ i : Ix3,n i.succ*v i.succ)=n 0*v 0 := by
    have h : -(n 0*v 0)+(∑ i : Ix3,n i.succ*v i.succ)=0 := hV
    linarith only [h]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ix3)
    (fun i=>n i.succ) (fun i=>v i.succ)
  rw [ortho,mul_pow] at cs
  change (n 0)^2*(v 0)^2≤A*B at cs
  rw [hA] at cs
  by_contra! bad
  have Bn : B-(v 0)^2≤0 := by
    have T : -(v 0)^2+B≤0 := by simpa only [graphMinkowskiPair,B,pow_two] using bad
    linarith only [T]
  have V := mul_nonpos_of_nonneg_of_nonpos n₀.le Bn
  have bZ : B=0 := by nlinarith only [cs,V,b₀]
  rw [bZ,mul_zero] at cs
  have sZ : (v 0)^2=0 := by
    exact le_antisymm (nonpos_of_mul_nonpos_right cs n₀) (sq_nonneg _)
  have ss := PiLp.norm_sq_eq_of_L2 (fun _ : Ix4=>ℝ) v
  rw [Fin.sum_univ_succ] at ss
  simp only [Real.norm_eq_abs,sq_abs] at ss
  change ‖v‖^2=(v 0)^2+B at ss
  rw [sZ,bZ,add_zero,pow_eq_zero_iff (by decide : (2:ℕ)≠0),norm_eq_zero] at ss
  exact hv ss

theorem actualStationaryGraph_written_metric_positive_of_same_normal
    (G : Cov2) (u : SpaceModel→ℝ) (x : SpaceModel)
    (hu : DifferentiableAt ℝ u x)
    (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (iso : ∀ u' v',chartB G (actualStationaryGraphWrittenInclusion u x) u' v'=
      graphMinkowskiPair (J u') (J v'))
    (n : SpaceTimeModel)
    (hN : chartB G (actualStationaryGraphWrittenInclusion u x) n n= -1)
    (orth : ∀ a,chartB G (actualStationaryGraphWrittenInclusion u x) n
      (fderiv ℝ (actualStationaryGraphWrittenInclusion u) x a)=0)
    (v : SpaceModel) (hv : v≠0) :
    0<endMatrixPair (actualStationaryGraphWrittenMetric G u x) v v := by
  rw [norm_cut_true_metric_all_slots G (actualStationaryGraphWrittenInclusion u)
    (actualStationaryGraphWrittenMetric G u) x v v (fun _ _=>rfl),iso]
  apply actualGraph_minkowski_orthogonal_to_unit_timelike_positive (J n)
  · rw [←iso,hN]
  · rw [←iso,orth]
  · intro e
    have D := actualStationaryGraph_written_tangent_injective u x hu
    have e' := J.injective (show J (fderiv ℝ (actualStationaryGraphWrittenInclusion u) x v)=J 0 by
      rw [e,map_zero])
    exact hv (D (e'.trans (map_zero _).symm))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualStationaryGraph_written_tangent
#print axioms EMClassification.Tod4.actualStationaryGraph_written_tangent_injective
#print axioms EMClassification.Tod4.actualGraph_minkowski_orthogonal_to_unit_timelike_positive
#print axioms EMClassification.Tod4.actualStationaryGraph_written_metric_positive_of_same_normal