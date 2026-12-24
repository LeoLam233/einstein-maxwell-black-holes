import integration_tod3.SpinActualOneFixedFamilyOfTruePhysicalInwardRoomsPaysTheCanonicalTracesForEveryDiracTestAndBothOrders

/-! To obtain the fixed compact face book, shrink open rooms
where the actual inward Maxwell fields are represented once.
The compact cover lives on the real seam band, including the
face points when choosing its centers; only the recorded
inward sub-band ever uses Maxwell readouts. It is independent
of the test, cutoff, or choice of comparison order. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function Metric Tod4 SpinClifford RestHarmonic
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9600000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

structure ActualFixedOriginalPhysicalInwardRoomSeed (A : ActualSpatialMetricAtlas M)
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (t : M→ℝ)
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo)) (p : M) where
  W : Set SpaceModel
  openW : IsOpen W
  center : A.chart p p∈W
  target : W⊆(A.chart p).target
  t₀ : SpaceModel→ℝ
  E₀ : SpaceModel→Tangent
  Z₀ : SpaceModel→Tangent
  tSmooth : ContDiffOn ℝ ∞ t₀ W
  eSmooth : ∀ i,ContDiffOn ℝ ∞ (fun y=>E₀ y i) W
  zSmooth : ∀ i,ContDiffOn ℝ ∞ (fun y=>Z₀ y i) W
  samePhysical : ∀ (x : U) (y : SpaceModel),y∈((A.restrictOpen U Uo).chart x).target→
    let F := A.transition x.val p
    (A.chart x.val).symm y∈(A.chart p).source→F y∈W→
      t₀ (F y)=t (((A.restrictOpen U Uo).chart x).symm y).val ∧
      actualNativeSpatialVectorPull F E₀ y=(fun i=>E.vector x y i) ∧
      actualNativeSpatialVectorPull F Z₀ y=(fun i=>Z.vector x y i)

theorem actual_spin_the_true_local_original_field_rooms_produce_one_finite_banded_inward_book_on_the_actual_compact_cut
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (t : M→ℝ)
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (K : Set M) (Kc : IsCompact K)
    (seed : ∀ p : K,ActualFixedOriginalPhysicalInwardRoomSeed A U Uo t E Z p.val) :
    ∃ (P : Finset K) (R : ∀ p : P,ActualFixedOriginalPhysicalInwardRoom A U Uo t E Z p.val.val),
      ∀ x∈U∩K,∃ p : P,x∈(R p).band := by
  classical
  choose r rp rc using (fun p : K=>Metric.isOpen_iff.1 (seed p).openW (A.chart p.val p.val) (seed p).center)
  let G := fun p : K=>(A.chart p.val).source∩A.chart p.val ⁻¹' ball (A.chart p.val p.val) (r p/2)
  have openG (p : K) : IsOpen (G p) :=
    (A.chart p.val).continuousOn.isOpen_inter_preimage (A.chart p.val).open_source Metric.isOpen_ball
  have center (p : K) : p.val∈G p :=
    ⟨A.memSource p.val,Metric.mem_ball_self (div_pos (rp p) (by norm_num))⟩
  obtain ⟨P,cov⟩ := Kc.elim_finite_subcover G openG
    (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,center ⟨x,hx⟩⟩)
  let R (j : P) : ActualFixedOriginalPhysicalInwardRoom A U Uo t E Z j.val.val := {
    band := U∩G j.val
    bandInside := inter_subset_left
    compactBand := closedBall (A.chart j.val.val j.val.val) (r j.val/2)
    room := (seed j.val).W
    compactness := isCompact_closedBall _ _
    roomOpen := (seed j.val).openW
    covered := (closedBall_subset_ball (by linarith only [rp j.val])).trans (rc j.val)
    insideTarget := (seed j.val).target
    registeredBand := fun x hx=>⟨hx.2.1,ball_subset_closedBall hx.2.2⟩
    threshold := (seed j.val).t₀
    electric := (seed j.val).E₀
    rotation := (seed j.val).Z₀
    smoothT := (seed j.val).tSmooth
    smoothE := (seed j.val).eSmooth
    smoothZ := (seed j.val).zSmooth
    originalRead := (seed j.val).samePhysical }
  refine ⟨P,R,fun x hx=>?_⟩
  obtain ⟨p,px⟩ := mem_iUnion.mp (cov hx.2)
  obtain ⟨pP,Px⟩ := mem_iUnion.mp px
  exact ⟨⟨p,pP⟩,hx.1,Px⟩

#print axioms actual_spin_the_true_local_original_field_rooms_produce_one_finite_banded_inward_book_on_the_actual_compact_cut
end
end EMClassification.Tod3.SwitchedFlux
