import C30RTod5SameDoubleNativeLorentzR2

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix
open scoped Topology ContDiff Manifold
noncomputable section

variable {B I E : Type*} [TopologicalSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : B→ℝ}

/-- The centered differential and scalar reference measure may use
a specified original chart at its actual physical center. This
chooses no new charts or metric coefficients. -/
def ActualFillingIndexedNativeLorentzBook.asPrescribedStationaryCoordinateBook
    {C : ActualPhysicalDoubleChartCover d I SpaceModel} (W : ActualFillingIndexedNativeLorentzBook C)
    (ι : ActualFillingDouble d→I) (H : ∀ p,p∈(C.chart (ι p)).source) :
    ActualFillingTimeInvariantMetricCoordinateBook (ActualFillingDouble d) where
  chart p := C.chart (ι p)
  at_source := H
  chart_change p q x X := by
    let i := ι p
    let j := ι q
    let T := (C.chart i).symm.trans (C.chart j)
    have tx : C.chart i x∈T.source := by
      change C.chart i x∈((C.chart i).symm.trans (C.chart j)).source
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨(C.chart i).map_source X.1,?_⟩
      change (C.chart i).symm (C.chart i x)∈(C.chart j).source
      rw [(C.chart i).left_inv X.1]
      exact X.2
    exact (C.transition i j).contDiffAt (T.open_source.mem_nhds tx)
  metric p := W.metric (ι p)
  smooth p a b := W.smooth (ι p) a b
  negative p y := W.negative (ι p) y
  symmetric p y := W.symmetric (ι p) y
  temporal p y := W.temporal (ι p) y
  covariance p q x X := W.covariance (ι p) (ι q) x X

/-- On every retained ordinary core point, on either copy, the
metric atlas used for the stationary graph equation can keep the
preassigned centered chart of the original quotient literally.
In particular functions on the true original chart retain their
values on the whole surviving read domain, as do their inverses.
This removes the freedom to compare receding graphs in unrelated
chosen centered coordinates. -/
theorem c30rTod5_the_actual_filling_reuses_at_every_retained_center_its_own_unaltered_original_quotient_chart
    {Q T : Type*} [TopologicalSpace Q]
    {K : Set Q} {a : K→ℝ} (C : ActualFillingOriginalInteriorAndTerminalCharts a Q T E)
    (L : (ℝ×E)≃L[ℝ]SpaceModel)
    (W : ActualFillingIndexedNativeLorentzBook (C.closedWrittenDoubleCover.repackNative L))
    (e : Q→OpenPartialHomeomorph Q SpaceModel) (ec : ∀ x,x∈(e x).source)
    (original : ∀ q x,x∈(C.core q).source→
      x.val∈(e q).source ∧ L (C.core q x)=e q x.val)
    (enters : ∀ q (x : K),0<a x→x.val∈(e q).source→x∈(C.core q).source) :
    let X := ActualFillingDouble a
    let D := C.closedWrittenDoubleCover.repackNative L
    let _ : ChartedSpace SpaceModel X := D.sameChartedSpace a
    ∃ A : ActualFillingTimeInvariantMetricCoordinateBook X,
      IsManifold CutModel ∞ X ∧
      (∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p) (A.chart p).source ∧
        ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target) ∧
      ∀ (x : K) (s : Bool),0<a x→
        let p := actualFillingDoubleIncl a s x
        let i : ActualFillingWrittenDoubleIndex Q T := .inl (s,x.val)
        A.chart p=D.chart i ∧ A.metric p=W.metric i ∧
        A.chart p p=e x.val x.val ∧
        (∀ y : K,0<a y→y.val∈(e x.val).source→
          let z := actualFillingDoubleIncl a s y
          z∈(A.chart p).source ∧ A.chart p z=e x.val y.val) ∧
        ∀ v∈(A.chart p).target,((A.chart p).symm v).val.2.val=(e x.val).symm v := by
  classical
  intro X D charted
  letI : ChartedSpace SpaceModel X := charted
  letI : IsManifold CutModel ∞ X := D.sameDoubleIsManifold a
  let i₀ (p : X) : ActualFillingWrittenDoubleIndex Q T := .inl (decide (0<p.val.1),p.val.2.val)
  let j (p : X) : ActualFillingWrittenDoubleIndex Q T :=
    if p∈(D.chart (i₀ p)).source then i₀ p else D.index a p
  have stay (p : X) : p∈(D.chart (j p)).source := by
    by_cases H : p∈(D.chart (i₀ p)).source
    · simpa only [j,if_pos H] using H
    · change p∈(D.chart (if p∈(D.chart (i₀ p)).source then i₀ p else D.index a p)).source
      rw [if_neg H]
      exact Classical.choose_spec (D.cover p)
  let A := W.asPrescribedStationaryCoordinateBook j stay
  have MC (i : ActualFillingWrittenDoubleIndex Q T) :
      D.chart i∈IsManifold.maximalAtlas CutModel ∞ X :=
    IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞)
      (show D.chart i∈range D.chart from ⟨i,rfl⟩)
  have positive_read (q : Q) (x : K) (s : Bool) (xC : x∈(C.core q).source) :
      let i : ActualFillingWrittenDoubleIndex Q T := .inl (s,q)
      let p := actualFillingDoubleIncl a s x
      p∈(D.chart i).source ∧ D.chart i p=e q x.val := by
    intro i p
    have raw := C.originalChartReadsSameCopyAndExactJoin.1 s q x xC
    have ps : p∈(D.chart i).source := by
      change p∈(C.closedWrittenDoubleCover.repackNativeChart L i).source
      rw [C.closedWrittenDoubleCover.repackNativeChart_source L i]
      exact raw.1
    refine ⟨ps,?_⟩
    change L (C.writtenDoubleChart i p)=e q x.val
    rw [raw.2]
    exact (original q x xC).2
  refine ⟨A,inferInstance,?_,?_⟩
  · intro p
    exact ⟨contMDiffOn_of_mem_maximalAtlas (MC (j p)),contMDiffOn_symm_of_mem_maximalAtlas (MC (j p))⟩
  · intro x s xp p i
    have srcCore : x∈(C.core x.val).source := enters x.val x xp (ec x.val)
    obtain ⟨pS,P⟩ := positive_read x.val x s srcCore
    have sign : decide (0<p.val.1)=s := by
      cases s
      · change decide (0< -a x)=false
        simp [not_lt_of_ge (neg_nonpos.mpr xp.le)]
      · change decide (0<a x)=true
        simp [xp]
    have iEq : i₀ p=i := by
      dsimp only [i₀,i]
      rw [sign]
      rfl
    have jEq : j p=i := by
      change (if p∈(D.chart (i₀ p)).source then i₀ p else D.index a p)=i
      rw [iEq]
      exact if_pos (show p∈(D.chart i).source from pS)
    have Ac : A.chart p=D.chart i := congrArg D.chart jEq
    have Am : A.metric p=W.metric i := congrArg W.metric jEq
    refine ⟨Ac,Am,Ac.symm ▸ P,?_,?_⟩
    · intro y yp ey z
      rw [Ac]
      exact positive_read x.val y s (enters x.val y yp ey)
    · intro v vT
      rw [Ac] at vT ⊢
      let z := (D.chart i).symm v
      have zS : z∈(D.chart i).source := (D.chart i).map_target vT
      have raw : z∈(C.writtenDoubleChart i).source := by
        change z∈(C.closedWrittenDoubleCover.repackNativeChart L i).source at zS
        rwa [C.closedWrittenDoubleCover.repackNativeChart_source L i] at zS
      have zC : z.val.2∈(C.core x.val).source := raw.1
      have H : z.val.2.val∈(e x.val).source := (original x.val z.val.2 zC).1
      have r : (D.chart i) z=v := (D.chart i).right_inv vT
      have w : L (C.core x.val z.val.2)=v := r
      rw [(original x.val z.val.2 zC).2] at w
      change z.val.2.val=(e x.val).symm v
      rw [←w,(e x.val).left_inv H]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_filling_reuses_at_every_retained_center_its_own_unaltered_original_quotient_chart
