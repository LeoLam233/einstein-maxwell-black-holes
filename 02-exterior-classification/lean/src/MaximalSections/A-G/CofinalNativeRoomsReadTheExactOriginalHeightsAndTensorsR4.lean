import C30RTod5TrueExhaustionCoreR2
import C30RTod5OneNativeSharpFamily
import C30RSeatHorizontalPhysicalExhaustion
import C30RTod5TheLiteralFillingCentersItsOriginalCoreChartsR2

namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

def c30rTod5PositiveFillingHeightOnOriginalBase
    {B : Type*} [TopologicalSpace B] (K : Set B) (d : K→ℝ)
    (h : ActualFillingDouble d→ℝ) (q : B) : ℝ := by
  classical
  exact if X : q∈K then h (actualFillingDoubleIncl d true ⟨q,X⟩) else 0

/-- On each actual compact original model room, a cofinal collection
of literal doubles eventually uses precisely the original centered
chart and all original metric columns, at arbitrary stationary time.
The solution read in that native room is the SAME quotient height,
so its exact weak equation can be taken from its own physical fill.
The continuations may use different compact doubles and different
positive parameters; no global identification of the filled spaces
or approximation of their chart transition is made. -/
theorem c30rTod5_each_actual_compact_original_room_gets_the_literal_cofinal_native_graph_and_tensor_reads
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (K W : ℕ→Set (C30RBase H)) (Wsub : ∀ n,W n⊆K n)
    (ex : ∀ T : Set (C30RBase H),IsCompact T→∀ᶠ n in atTop,T⊆W n)
    (d : ∀ n,K n→ℝ)
    (A : ∀ n,ActualSpatialMetricAtlas (ActualFillingDouble (d n)))
    (G : ∀ n,C30RTod5ActualSameFillingSharpFamily (A n))
    (h : ∀ n,ActualFillingDouble (d n)→ᵇℝ) (t : ℕ→ℝ)
    (register :
      letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
      ∀ (n : ℕ) (p q : W n),q.val∈(extChartAt CutModel p.val).source→
        let P := actualFillingDoubleIncl (d n) true ⟨p.val,Wsub n p.property⟩
        let R := actualFillingDoubleIncl (d n) true ⟨q.val,Wsub n q.property⟩
        let y := (extChartAt CutModel p.val) q.val
        R∈((A n).chart P).source ∧ (A n).chart P R=y ∧
        ∀ a : ℝ,(G n).G (t n) P y =
          c30rGSharpFromOriginal D Q p.val (t n) (actualAxisRepack.symm (a,y))) :
    letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
    let u (n : ℕ) := c30rTod5PositiveFillingHeightOnOriginalBase (K n) (d n) (h n)
    ∀ (p : C30RBase H) (V : Set SpaceModel),
      IsCompact V→(extChartAt CutModel p) p∈V→V⊆(extChartAt CutModel p).target→
      ∀ᶠ n in atTop,∃ P : ActualFillingDouble (d n),
        V⊆((A n).chart P).target ∧
        EqOn (c30rNativeHeight H (u n) p) (h n∘((A n).chart P).symm) V ∧
        ∀ a y,y∈V→c30rGSharpFromOriginal D Q p (t n) (actualAxisRepack.symm (a,y))=
          ((G n).nativeSharp (t n)).metricAt (t n) P (actualAxisRepack.symm (a,y)) := by
  classical
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
  intro u p V Vc hp Vt
  let e := extChartAt CutModel p
  let U := e.symm '' V
  have Up : p∈U :=
    ⟨e p,hp,e.left_inv (mem_extChartAt_source p)⟩
  have Uc : IsCompact U :=
    Vc.image_of_continuousOn ((contMDiffOn_extChartAt_symm (I:=CutModel) (n:=∞) p).continuousOn.mono Vt)
  filter_upwards [ex U Uc] with n N
  let pp : W n := ⟨p,N Up⟩
  let P := actualFillingDoubleIncl (d n) true ⟨p,Wsub n pp.property⟩
  have src (y : SpaceModel) (Y : y∈V) :
      let q : W n := ⟨e.symm y,N (mem_image_of_mem e.symm Y)⟩
      let B := actualFillingDoubleIncl (d n) true ⟨q.val,Wsub n q.property⟩
      B∈((A n).chart P).source ∧ (A n).chart P B=y ∧
      ∀ a : ℝ,(G n).G (t n) P y=
        c30rGSharpFromOriginal D Q p (t n) (actualAxisRepack.symm (a,y)) := by
    intro q B
    have Qs : q.val∈e.source := e.symm.map_source (Vt Y)
    have R := register n pp q Qs
    change B∈((A n).chart P).source ∧ (A n).chart P B=e (e.symm y) ∧
      ∀ a : ℝ,(G n).G (t n) P (e (e.symm y))=
        c30rGSharpFromOriginal D Q p (t n) (actualAxisRepack.symm (a,e (e.symm y))) at R
    rwa [e.right_inv (Vt Y)] at R
  refine ⟨P,?_,?_,?_⟩
  · intro y Y
    obtain ⟨Bs,read,_⟩ := src y Y
    exact read ▸ ((A n).chart P).map_source Bs
  · intro y Y
    let q : W n := ⟨e.symm y,N (mem_image_of_mem e.symm Y)⟩
    let B := actualFillingDoubleIncl (d n) true ⟨q.val,Wsub n q.property⟩
    obtain ⟨Bs,read,_⟩ := src y Y
    change (A n).chart P B=y at read
    have rr : ((A n).chart P).symm y=B := by rw [←read,((A n).chart P).left_inv Bs]
    change c30rTod5PositiveFillingHeightOnOriginalBase (K n) (d n) (h n) (e.symm y)=_
    rw [show (h n∘((A n).chart P).symm) y=h n B from congrArg (h n) rr]
    unfold c30rTod5PositiveFillingHeightOnOriginalBase
    rw [dite_eq_left (Wsub n q.property)]
  · intro a y Y
    have eqz : ((G n).nativeSharp (t n)).metricAt (t n) P (actualAxisRepack.symm (a,y))=
        ((G n).nativeSharp (t n)).metricAt (t n) P (actualFillingNativeADMRead P y) := by
      unfold ActualFillingNativeADMAtlas.metricAt actualFillingNativeADMRead
      simp only [ContinuousLinearEquiv.apply_symm_apply]
    rw [eqz,(G n).nativeSharpReadsAllOriginalMetricSlots]
    exact ((src y Y).2.2 a).symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_each_actual_compact_original_room_gets_the_literal_cofinal_native_graph_and_tensor_reads
