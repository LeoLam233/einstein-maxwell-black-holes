import integration_tod3.StationaryActualCoordinateJets

/-! C30R L2110–L2134: the true Ricci derivative in the fixed
original GNC coordinates, with all product factors retained.
This is the exact pre-Taylor formula for the same metric g. -/
namespace EMClassification.WedgeEdge
open EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

private theorem gnc_actual_written_partial_sub
    (f h:SpaceTimeModel→ℝ) (x:SpaceTimeModel) (k:Ix4)
    (hf:DifferentiableAt ℝ f x) (hh:DifferentiableAt ℝ h x) :
    chartPartial (fun z=>f z-h z) x k=chartPartial f x k-chartPartial h x k := by
  change (fderiv ℝ (f-h) x) (eAxis k)=_
  rw [(hf.hasFDerivAt.sub hh.hasFDerivAt).fderiv]
  rfl

theorem gnc_actual_Ricci_time_derivative_keeps_all_slots
    (g:Cov2) (x:SpaceTimeModel) (i j:Ix4)
    (regular:∀ p q t:Ix4,ContDiffAt ℝ 2 (fun z=>christoffel g z p q t) x) :
    let C := fun (z:SpaceTimeModel) (p q t:Ix4)=>christoffel g z p q t
    let P := fun (z:SpaceTimeModel) (p q t:Ix4)=>chartPartial (fun y=>C y p q t) z 0
    chartPartial (fun z=>ricci g z i j) x 0=
    ∑ k:Ix4, (chartPartial (fun z=>P z k i j) x k-
      chartPartial (fun z=>P z k i k) x j+
      ∑ l:Ix4, (P x k k l*C x l i j+C x k k l*P x l i j-
        (P x k j l*C x l i k+C x k j l*P x l i k))) := by
  let C := fun (p q t:Ix4) (z:SpaceTimeModel)=>christoffel g z p q t
  let P := fun (p q t:Ix4) (z:SpaceTimeModel)=>chartPartial (C p q t) z 0
  have D (p q t:Ix4) : DifferentiableAt ℝ (C p q t) x :=
    (regular p q t).differentiableAt (by decide)
  have D2 (p q t d:Ix4) : DifferentiableAt ℝ (fun z=>chartPartial (C p q t) z d) x := by
    have H : DifferentiableAt ℝ (fderiv ℝ (C p q t)) x :=
      ((regular p q t).fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
    exact (ContinuousLinearMap.apply ℝ ℝ (eAxis d)).differentiableAt.comp x H
  let V := fun (k l:Ix4) (z:SpaceTimeModel)=>C k k l z*C l i j z-C k j l z*C l i k z
  have DV (k l:Ix4) : DifferentiableAt ℝ (V k l) x :=
    ((D _ _ _).mul (D _ _ _)).sub ((D _ _ _).mul (D _ _ _))
  let A := fun (k:Ix4) (z:SpaceTimeModel)=>
    chartPartial (C k i j) z k-chartPartial (C k i k) z j
  have DA (k:Ix4) : DifferentiableAt ℝ (A k) x := (D2 _ _ _ _).sub (D2 _ _ _ _)
  let B := fun (k:Ix4) (z:SpaceTimeModel)=>∑ l:Ix4,V k l z
  have DB (k:Ix4) : DifferentiableAt ℝ (B k) x := by
    change DifferentiableAt ℝ (∑ l:Ix4,V k l) x
    exact DifferentiableAt.sum (fun l _=>DV k l)
  let R := fun (k:Ix4) (z:SpaceTimeModel)=>A k z+B k z
  have DR (k:Ix4) : DifferentiableAt ℝ (R k) x := (DA k).add (DB k)
  change chartPartial (fun z=>∑ k:Ix4,R k z) x 0=
    ∑ k:Ix4, (chartPartial (P k i j) x k-chartPartial (P k i k) x j+
      ∑ l:Ix4, (P k k l x*C l i j x+C k k l x*P l i j x-
        (P k j l x*C l i k x+C k j l x*P l i k x)))
  rw [actual_partial_fun_sum R x 0 DR]
  apply Finset.sum_congr rfl
  intro k _
  change chartPartial (fun z=>A k z+B k z) x 0=_
  rw [actual_written_partial_add _ _ _ _ (DA k) (DB k)]
  have A' : chartPartial (A k) x 0=
      chartPartial (P k i j) x k-chartPartial (P k i k) x j := by
    unfold A
    rw [gnc_actual_written_partial_sub _ _ _ _ (D2 k i j k) (D2 k i k j),
      actual_scalarChartPartial_second_symm (C k i j) x (regular k i j) 0 k,
      actual_scalarChartPartial_second_symm (C k i k) x (regular k i k) 0 j]
  rw [A']
  congr 1
  unfold B
  rw [actual_partial_fun_sum _ _ _ (DV k)]
  apply Finset.sum_congr rfl
  intro l _
  unfold V
  rw [gnc_actual_written_partial_sub (fun z=>C k k l z*C l i j z)
      (fun z=>C k j l z*C l i k z) x 0
      ((D k k l).mul (D l i j)) ((D k j l).mul (D l i k)),
    actual_written_partial_mul _ _ _ _ (D k k l) (D l i j),
    actual_written_partial_mul _ _ _ _ (D k j l) (D l i k)]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_Ricci_time_derivative_keeps_all_slots
