import C30RSeatSpin.OriginalPhysicalTheSameTrueEndObserverTransfersItsMeasuredGraphAngleToTheFixedCoreClockWithoutAnotherGradientClock

/-! On a fixed genuine compact physical (parameter,time,space) window, the
actual measured end observer needs no separately supplied coordinate
cost. Its true clock, full inverse metric and positive clock norm give
one bound in those same coordinates, for the same normal on each rim.
No normal or angle is transferred between unrelated ambient metrics. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

theorem c30rTod2_the_actual_measured_material_clock_has_one_bound_on_its_own_observer_columns_throughout_a_true_compact_parameter_room
    (G : ℝ→Cov2) (β : SpaceTimeModel→ℝ)
    (K : Set (ℝ×SpaceTimeModel)) (Kc : IsCompact K)
    (W : Set (ℝ×SpaceTimeModel)) (KW : K⊆W)
    (O : Set SpaceTimeModel) (Oo : IsOpen O)
    (proj : MapsTo Prod.snd W O)
    (gc : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) W)
    (gd : ∀ z∈W,(G z.1 z.2).det≠0)
    (bc : ContDiffOn ℝ 2 β O)
    (pos : ∀ z∈K,0<graphActualClockSquare (G z.1) β z.2) :
    ∃ M≥0,∀ z∈K,∀ i : Ix4,|graphActualTemporalObserver (G z.1) β z.2 i|≤M := by
  let E := ℝ×SpaceTimeModel
  let q : E→ℝ := fun z=>graphActualClockSquare (G z.1) β z.2
  let a : E→Ix4→ℝ := fun z=>graphActualClockCovector β z.2
  let w : E→SpaceTimeModel := fun z=>graphActualClockGradient (G z.1) β z.2
  let v : E→SpaceTimeModel := fun z=>graphActualTemporalObserver (G z.1) β z.2
  have db (i : Ix4) :
      ContinuousOn (fun z : E=>a z i) W := by
    have j : ContDiffOn ℝ 1 (fun x=>chartPartial β x i) O :=
      ((bc.fderiv_of_isOpen Oo (m:=1) (by norm_num)).clm_apply contDiffOn_const)
    exact j.continuousOn.comp continuous_snd.continuousOn proj
  have I (i j : Ix4) : ContinuousOn (fun z : E=>((G z.1 z.2)⁻¹) i j) W :=
    (actualMatrix_inverse_coefficient_contDiffOn W (fun z : E=>G z.1 z.2) gc gd i j).continuousOn
  have wc (i : Ix4) : ContinuousOn (fun z : E=>w z i) W := by
    change ContinuousOn (fun z : E=>∑ j : Ix4,((G z.1 z.2)⁻¹) i j*a z j) W
    exact continuousOn_finsetSum _ (fun j _=>(I i j).mul (db j))
  have qc : ContinuousOn q W := by
    change ContinuousOn (fun z : E=>-(∑ i : Ix4,a z i*w z i)) W
    exact (continuousOn_finsetSum _ (fun i _=>(db i).mul (wc i))).neg
  have sq : ContinuousOn (fun z : E=>-(q z)^(-(1/2):ℝ)) K :=
    ((qc.mono KW).rpow_const (fun z Z=>Or.inl (ne_of_gt (pos z Z)))).neg
  have vc (i : Ix4) : ContinuousOn (fun z : E=>|v z i|) K := by
    change ContinuousOn (fun z : E=>|(-(q z)^(-(1/2):ℝ))*w z i|) K
    exact (sq.mul ((wc i).mono KW)).abs
  let B := fun z : E=>∑ i : Ix4,|v z i|
  have Bc : ContinuousOn B K := continuousOn_finsetSum _ (fun i _=>vc i)
  obtain ⟨A,Ab⟩ := (Kc.image_of_continuousOn Bc).bddAbove
  refine ⟨max 0 A,le_max_left _ _,?_⟩
  intro z Z i
  have price : B z≤A := Ab (mem_image_of_mem B Z)
  exact ((Finset.single_le_sum (fun j _=>abs_nonneg (v z j)) (Finset.mem_univ i)).trans price).trans
    (le_max_right _ _)

/-- A fixed true measured end clock on a compact receiving window
therefore controls the comparison angle of every actual rim normal
there without providing an additional material observer-column bound. -/
theorem c30rTod2_the_fixed_compact_material_observer_price_transfers_every_same_rim_normal_to_the_original_weighted_clock
    (G : ℝ→Cov2) (β θ : SpaceTimeModel→ℝ)
    (K : Set (ℝ×SpaceTimeModel)) (Kc : IsCompact K)
    (W : Set (ℝ×SpaceTimeModel)) (KW : K⊆W)
    (O : Set SpaceTimeModel) (Oo : IsOpen O)
    (proj : MapsTo Prod.snd W O)
    (gc : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) W)
    (gd : ∀ z∈W,(G z.1 z.2).det≠0)
    (bc : ContDiffOn ℝ 2 β O)
    (pos : ∀ z∈K,0<graphActualClockSquare (G z.1) β z.2)
    (ss : ∀ z∈K,(G z.1 z.2).transpose=G z.1 z.2)
    (Lor : ∀ z∈K,∃ J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,chartB (G z.1) z.2 a b=graphMinkowskiPair (J a) (J b))
    (a b C L m : ℝ) (C₀ : 0≤C) (L₀ : 0<L) (m₀ : 0≤m)
    (R : ∀ z∈K,C30RLead14OriginalWeightedReserve (G z.1) θ z.2 a b C L) :
    ∃ T≥0,∀ z∈K,∀ n : SpaceTimeModel,
      chartB (G z.1) z.2 n n= -1 →
      -chartB (G z.1) z.2 n (graphActualTemporalObserver (G z.1) β z.2) ∈ Ioc 0 m →
      |chartB (G z.1) z.2 n (graphActualTemporalObserver (G z.1) θ z.2)|≤T := by
  obtain ⟨M,M₀,cols⟩ :=
    c30rTod2_the_actual_measured_material_clock_has_one_bound_on_its_own_observer_columns_throughout_a_true_compact_parameter_room
      G β K Kc W KW O Oo proj gc gd bc pos
  let T := 2*m*(4*(M*C)/Real.sqrt L)
  have T₀ : 0≤T := by unfold T; positivity
  refine ⟨T,T₀,?_⟩
  intro z Z n nn old
  let v := graphActualTemporalObserver (G z.1) β z.2
  have d : IsUnit (G z.1 z.2).det := isUnit_iff_ne_zero.mpr (gd z (KW Z))
  have vv : chartB (G z.1) z.2 v v= -1 := actualGraph_temporalObserver_unit _ _ _ d (pos z Z)
  obtain ⟨J,F⟩ := Lor z Z
  exact c30rTod2_the_same_actual_annular_graph_angle_controls_its_fixed_core_comparison_angle_using_any_true_native_unit_observer
    (G z.1) z.2 n v θ a b C L M m (R z Z) d (ss z Z) J F nn vv M₀ m₀ (cols z Z) old

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_actual_measured_material_clock_has_one_bound_on_its_own_observer_columns_throughout_a_true_compact_parameter_room
#print axioms EMClassification.Tod4.c30rTod2_the_fixed_compact_material_observer_price_transfers_every_same_rim_normal_to_the_original_weighted_clock

