import C30RSeatSpin.OriginalPhysicalTheActualContactFamilySelectsOneLateComparisonClockAndPaysAllItsCompactCorePricesBeforeCompactnessR2

/-! The actual compact comparison core chooses finitely many of its
own native quotient charts before either the later filling or the
reference graph is picked. The price tiles are compact parts of
that very same core; at a boundary point they never price a
different point outside the true comparison region. -/

namespace EMClassification.Tod4
open Set Filter Function Metric
open Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- The retained compact core itself yields true fixed compact
space-time price tiles for its weighted comparison argument.
Every tile is written in an actual original quotient chart and
projects back to the same core, including on its frontier. -/
theorem c30rTod2_one_original_compact_core_produces_its_finite_true_chart_tubes_in_its_fixed_open_buffer
    (K O : Set (C30RBase H)) (Kc : IsCompact K) (Oo : IsOpen O) (KO : K⊆O)
    (lo hi : ℝ) :
    letI := H.actualOrbitChartedSpace
    ∃ I : Finset K,∃ E : I→Set SpaceModel,
      (∀ i,IsCompact (E i)) ∧
      (∀ i,E i⊆(extChartAt CutModel i.val.val).target) ∧
      (∀ i y,y∈E i→(extChartAt CutModel i.val.val).symm y∈K) ∧
      (∀ x∈K,∃ i : I,x∈(extChartAt CutModel i.val.val).source ∧
        (extChartAt CutModel i.val.val) x∈E i) ∧
      ∀ i : I,
        let W := actualAxisRepack.symm '' (Icc lo hi×ˢE i)
        IsCompact W ∧ ∀ z∈W,c30rInsideSource H i.val.val z ∧
          (extChartAt CutModel i.val.val).symm (actualAxisRepack z).2∈K := by
  letI := H.actualOrbitChartedSpace
  letI : T2Space (C30RBase H) := H.actualOutsideOrbitT2
  classical
  let j (p : K) := extChartAt CutModel p.val
  let V (p : K) := (j p).target∩(j p).symm ⁻¹' O
  have Vo (p : K) : IsOpen (V p) :=
    (continuousOn_extChartAt_symm (I:=CutModel) p.val).isOpen_inter_preimage
      (isOpen_extChartAt_target (I:=CutModel) p.val) Oo
  have here (p : K) : j p p.val∈V p := by
    have ps : p.val∈(j p).source := mem_extChartAt_source p.val
    refine ⟨(j p).map_source ps,?_⟩
    change (j p).symm (j p p.val)∈O
    rw [(j p).left_inv ps]
    exact KO p.property
  have radii (p : K) : ∃ r>0,ball (j p p.val) r⊆V p :=
    Metric.mem_nhds_iff.mp ((Vo p).mem_nhds (here p))
  choose r rp small using radii
  let U (p : K) := (j p).source∩(j p) ⁻¹' ball (j p p.val) (r p/2)
  have Uo (p : K) : IsOpen (U p) :=
    (continuousOn_extChartAt (I:=CutModel) p.val).isOpen_inter_preimage
      (isOpen_extChartAt_source p.val) isOpen_ball
  have cover : K⊆⋃ p : K,U p := by
    intro x X
    exact mem_iUnion.mpr ⟨⟨x,X⟩,mem_extChartAt_source x,mem_ball_self (half_pos (rp ⟨x,X⟩))⟩
  obtain ⟨I,IC⟩ := Kc.elim_finite_subcover U Uo cover
  let B (i : I) := closedBall (j i.val i.val.val) (r i.val/2)
  have BV (i : I) : B i⊆V i.val :=
    (closedBall_subset_ball (half_lt_self (rp i.val))).trans (small i.val)
  let K' (i : I) := K∩(j i.val).symm '' B i
  have Kc' (i : I) : IsCompact (K' i) := Kc.inter_right
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I:=CutModel) i.val.val).mono (fun y Y=>(BV i Y).1))).isClosed
  have Src (i : I) : K' i⊆(j i.val).source := by
    rintro x ⟨_,y,Y,rfl⟩
    exact (j i.val).map_target (BV i Y).1
  let E (i : I) := (j i.val) '' K' i
  refine ⟨I,E,(fun i=>(Kc' i).image_of_continuousOn
    ((continuousOn_extChartAt (I:=CutModel) i.val.val).mono (Src i))),?_,?_,?_,?_⟩
  · rintro i _ ⟨x,X,rfl⟩
    exact (j i.val).map_source (Src i X)
  · rintro i _ ⟨x,X,rfl⟩
    change (j i.val).symm (j i.val x)∈K
    rw [(j i.val).left_inv (Src i X)]
    exact X.1
  · intro x X
    obtain ⟨q,qi,qU⟩ := mem_iUnion₂.mp (IC X)
    let i : I := ⟨q,qi⟩
    have xB : j q x∈B i := ball_subset_closedBall qU.2
    have memK : x∈K' i :=
      ⟨X,j q x,xB,(j q).left_inv qU.1⟩
    exact ⟨i,qU.1,x,memK,rfl⟩
  · intro i W
    have EC : IsCompact (E i) :=
      (Kc' i).image_of_continuousOn ((continuousOn_extChartAt (I:=CutModel) i.val.val).mono (Src i))
    refine ⟨(isCompact_Icc.prod EC).image actualAxisRepack.symm.continuous,?_⟩
    rintro _ ⟨⟨t,y⟩,⟨_,⟨x,X,eq⟩⟩,rfl⟩
    have S : x∈(j i.val).source := Src i X
    change j i.val x=y at eq
    have et : y∈(j i.val).target := eq ▸ (j i.val).map_source S
    have inK : (j i.val).symm y∈K := by
      rw [←eq,(j i.val).left_inv S]
      exact X.1
    constructor
    · change (actualAxisRepack (actualAxisRepack.symm (t,y))).2∈(j i.val).target
      rwa [ContinuousLinearEquiv.apply_symm_apply]
    · change (j i.val).symm (actualAxisRepack (actualAxisRepack.symm (t,y))).2∈K
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact inK

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_one_original_compact_core_produces_its_finite_true_chart_tubes_in_its_fixed_open_buffer
