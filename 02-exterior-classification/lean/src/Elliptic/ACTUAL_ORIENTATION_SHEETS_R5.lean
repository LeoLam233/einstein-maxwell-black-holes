import TOD4_DISCRETE_COCYCLE_SECTIONS_R2
import TOD4_ACTUAL_ORIENTATION_JACOBIAN_R3
import TOD4_PHYSICAL_GERM_GLUE_R3

/-! The actual orientation is propagated from a chosen far sheet through
the nonzero real chart determinant cocycle. No value of F is used to
define its sign. -/
namespace EMClassification.Tod4
open Set Filter
open scoped Manifold Topology
noncomputable section

def signFromSheet (b : Bool) : ℝ := if b then 1 else -1

def orientedSheetAction (d : ℝ) (b : Bool) : Bool := if 0 < d then b else !b

theorem orientedSheetAction_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (c : Bool) :
    orientedSheetAction a (orientedSheetAction b c) = orientedSheetAction (a*b) c := by
  rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
  · simp [orientedSheetAction, not_lt_of_ge ha'.le, not_lt_of_ge hb'.le,
      mul_pos_of_neg_of_neg ha' hb']
  · simp [orientedSheetAction, not_lt_of_ge ha'.le, hb',
      not_lt_of_ge (mul_neg_of_neg_of_pos ha' hb').le]
  · simp [orientedSheetAction, ha', not_lt_of_ge hb'.le,
      not_lt_of_ge (mul_neg_of_pos_of_neg ha' hb').le]
  · simp [orientedSheetAction, ha', hb', mul_pos ha' hb']

theorem sheetSign_positive_transition {d : ℝ} (hd : d ≠ 0) (b : Bool) :
    0 < signFromSheet b * signFromSheet (orientedSheetAction d b) * d := by
  rcases lt_or_gt_of_ne hd with hn | hp
  · cases b <;> simp [signFromSheet, orientedSheetAction, not_lt_of_ge hn.le, hn]
  · cases b <;> simp [signFromSheet, orientedSheetAction, hp]

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actualExterior_chartSheetOrientation
    (H : ClassificationInput (M:=M) (S:=S)) (b : H.outside) (c : Bool)
    (hdet : ∀ p q : M, ContinuousOn (orientationTransitionDet p q)
      ((extChartAt STModel p).source ∩ (extChartAt STModel q).source)) :
    ∃ s : M → H.outside → ℝ,
      (∀ p, ContinuousOn (s p) (Subtype.val ⁻¹' (extChartAt STModel p).source)) ∧
      (∀ p x, s p x = 1 ∨ s p x = -1) ∧
      (∀ p q x : M, ∀ hx : x ∈ H.outside,
        x ∈ (extChartAt STModel p).source → x ∈ (extChartAt STModel q).source →
        0 < s p ⟨x,hx⟩ * s q ⟨x,hx⟩ * orientationTransitionDet p q x) ∧
      s b.val b = signFromSheet c := by
  let _ : SimplyConnectedSpace H.outside := H.actualOutside_simplyConnected
  let _ : LocallyPathConnectedSpace H.outside := actualOutside_locallyPathConnected H
  let _ : TopologicalSpace Bool := ⊥
  let _ : DiscreteTopology Bool := ⟨rfl⟩
  let U (p : M) : Set H.outside := Subtype.val ⁻¹' (extChartAt STModel p).source
  let δ (p q : M) (x : H.outside) : ℝ := orientationTransitionDet p q x.val
  have hU (p : M) : IsOpen (U p) := (isOpen_extChartAt_source p).preimage continuous_subtype_val
  have hdc (p q : M) : ContinuousOn (δ p q) (U p ∩ U q) :=
    (hdet p q).comp continuous_subtype_val.continuousOn (fun _ hy => hy)
  let A : DiscreteCocycle H.outside M Bool :=
    { U := U
      isOpenU := hU
      idx := Subtype.val
      memU := fun x => mem_extChartAt_source x.val
      transport := fun p q x => orientedSheetAction (δ p q x)
      self := by
        intro p x hx v
        have hj : δ p p x = 1 := by
          change (writtenCoordMatrix (actualTransitionJacobian p p x.val)).det = 1
          rw [actualTransitionJacobian_self hx, writtenCoordMatrix_id, Matrix.det_one]
        simp [orientedSheetAction,hj]
      comp := by
        intro i j k x hx v
        have hij : δ i j x ≠ 0 := actualOrientationTransition_nonzero hx.1.1 hx.1.2
        have hjk : δ j k x ≠ 0 := actualOrientationTransition_nonzero hx.1.2 hx.2
        have h := actualOrientationTransition_comp hx.1.1 hx.1.2 hx.2
        change δ i k x = δ j k x * δ i j x at h
        rw [h]
        exact orientedSheetAction_mul hjk hij v
      locally := by
        intro i j x hx
        have hd : δ i j x ≠ 0 := actualOrientationTransition_nonzero hx.1 hx.2
        have hc := (hdc i j).continuousAt (((hU i).inter (hU j)).mem_nhds hx)
        rcases lt_or_gt_of_ne hd with hn | hp
        · filter_upwards [hc.eventually (Iio_mem_nhds hn)] with y hy
          change δ i j y < 0 at hy
          change orientedSheetAction (δ i j y) = orientedSheetAction (δ i j x)
          funext c'
          have hy0 : ¬ 0 < δ i j y := not_lt_of_ge hy.le
          have hn0 : ¬ 0 < δ i j x := not_lt_of_ge hn.le
          simp [orientedSheetAction,hy0,hn0]
        · filter_upwards [hc.eventually (Ioi_mem_nhds hp)] with y hy
          change 0 < δ i j y at hy
          change orientedSheetAction (δ i j y) = orientedSheetAction (δ i j x)
          funext c'
          simp [orientedSheetAction,hy,hp] }
  obtain ⟨s,hs,hchange,hbase⟩ := A.section b c
  have hsign : Continuous signFromSheet := continuous_of_discreteTopology
  refine ⟨fun p x => signFromSheet (s p x), fun p => hsign.comp_continuousOn (hs p),
    ?_, ?_, congrArg signFromSheet hbase⟩
  · intro p x
    by_cases h : s p x = true
    · exact Or.inl (by simp [signFromSheet,h])
    · exact Or.inr (by simp [signFromSheet,h])
  · intro p q x hx hp hq
    let y : H.outside := ⟨x,hx⟩
    have he := hchange p q y ⟨hp,hq⟩
    change orientedSheetAction (orientationTransitionDet p q x) (s p y) = s q y at he
    change 0 < signFromSheet (s p y) * signFromSheet (s q y) * orientationTransitionDet p q x
    rw [←he]
    exact sheetSign_positive_transition (actualOrientationTransition_nonzero hp hq) (s p y)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.orientedSheetAction_mul
#print axioms EMClassification.Tod4.sheetSign_positive_transition
#print axioms EMClassification.Tod4.actualExterior_chartSheetOrientation
