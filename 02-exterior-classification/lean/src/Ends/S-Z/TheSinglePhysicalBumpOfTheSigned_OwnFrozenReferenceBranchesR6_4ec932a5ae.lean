import C30RSeatEndsTheOneSignedTestOnTheGenuineDegreeSectionCanBePutSimultaneouslyInsideEveryActualInverseBranchWindowAndOutsideAllUnservedOriginalPointsBeforeCountingR4
import C30RSeatEndsTheSignedUnitTestOnTheOriginalR20SectionCountsTheTrueZeroTimeReferenceFibreByAddingItsActualFiniteInverseChartsWithTheirOwnPhysicalClockCorrectionsR3
open Set Filter Function Topology Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic Tod3.SpinClifford
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The real-radius and subtype-radius fibres of the SAME physical b are
canonically equivalent on an interior truncation. No statement about the
Jacobian or multiplicity of the angular recut appears. -/
def nativeFullRadiusFibreEquiv {H:ClassificationInput (M:=M) (S:=S)}
    {R:OriginalC30RSignedDegreeSection H}{c:edgeComponents R.sectionSet}
    (D:PhysicalReferenceForOneOriginalMark R c)(r:ℝ)(bound:r≤D.a)
    (q:OrbitSpace H.flow H.outside)(b:ℝ×↥c.val→OrbitSpace H.flow H.outside)
    (written:∀z:↥(Ioo (0:ℝ) D.a)×↥c.val,b (z.1.val,z.2)=D.b z):
    {z:ℝ×↥c.val // z.1∈Ioo 0 r ∧ b z=q} ≃ actualSourceBranchFibre D r q where
  toFun z :=
    let p : ↥(Ioo (0:ℝ) D.a) × ↥c.val := (⟨z.val.1,z.property.1.1,z.property.1.2.trans_le bound⟩,z.val.2)
    ⟨p,z.property.1.2,(written p).symm.trans z.property.2⟩
  invFun z := ⟨(z.val.1.val,z.val.2),⟨z.val.1.property.1,z.property.1⟩,(written z.val).trans z.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Realize the finite inverse sheets for the single normalized signed
test as actual open coordinate readers for its branch integral.  Every
reader uses the same test/chart, its own original angle window, and the
old projected b; source disjointness is inherited all the way from the
native inverse and a point in the support is captured by a reader.
The differentiability input concerns b in its ordinary angular product
coordinates, not the newly constructed inverse T or an integral. -/
theorem the_common_physical_signed_test_reads_every_frozen_inverse_branch_in_its_own_genuine_angular_chart_with_actual_disjoint_support
    {H:ClassificationInput (M:=M) (S:=S)}
    {R:OriginalC30RSignedDegreeSection H}{c:edgeComponents R.sectionSet}
    (D:PhysicalReferenceForOneOriginalMark R c)(r:ℝ)(bound:r≤D.a)
    (q:OrbitSpace H.flow H.outside)(b:ℝ×↥c.val→OrbitSpace H.flow H.outside)
    (written:∀z:↥(Ioo (0:ℝ) D.a)×↥c.val,b (z.1.val,z.2)=D.b z)
    (α:ActualOriginalAngleMetricAtlas ↥c.val)(e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (W:Set (OrbitSpace H.flow H.outside))(K:Set SpaceModel)(target:K⊆e.target)(inside:e.symm '' K⊆W)
    (lo hi:ℝ):
    let X:=↥(Ioo (0:ℝ) D.a)×↥c.val;let Y:=ℝ×↥c.val
    let B:=actualSourceBranchFibre D r q;let B':={z:Y // z.1∈Ioo 0 r ∧ b z=q}
    let incl:=fun z:X=>(z.1.val,z.2)
    ∀(Z:B→Set X)(θ:B→↥c.val),HasNativeInverseReadersInside D r q W Z→
    (∀j:B,∀z∈Z j,z.1.val∈Ioo lo hi ∧ z.2∈(α.chart (θ j)).source)→
    (∀j:B,∀z∈Z j,D.b z∈e.source→let E:=originalEndTrueAngularProductRoom α (θ j)
      ContDiffAt ℝ ∞ ((e∘b)∘E.symm) (E (incl z)))→
    ∃T:B'→OriginalReferenceInverseRead α b e K lo hi,
      Pairwise (fun j k=>Disjoint (T j).T.source (T k).T.source) ∧
      (∀j:B',(T j).angle=θ (nativeFullRadiusFibreEquiv D r bound q b written j)) ∧
      ∀x:X,x.1.val<r→D.b x∈e.symm '' K→∃j:B',incl x∈(T j).T.source:=by
  classical
  intro X Y B B' incl Z θ existing angular smooth
  let toOld : B' ≃ B := nativeFullRadiusFibreEquiv D r bound q b written
  obtain ⟨_,A,U,disj,props,cover⟩:=existing
  obtain ⟨l,cl⟩:=c.property
  have ly:l∈c.val:=cl ▸ mem_connectedComponent
  letI:Nonempty X:=⟨(⟨D.use/2,by linarith [D.positive],by linarith [D.positive,D.bound]⟩,⟨l,ly⟩)⟩
  have op:Topology.IsOpenEmbedding incl :=
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap Topology.IsOpenEmbedding.id)
  let S:=op.toOpenPartialHomeomorph incl
  have sx(x:X):x∈S.source:=by rw [op.toOpenPartialHomeomorph_source];exact mem_univ _
  have sv(x:X):S x=incl x:=congrFun (op.toOpenPartialHomeomorph_apply _) x
  let T:=fun j:B=>(S.symm.trans ((A j).restrOpen (U j) (props j).1)).trans e
  have input(j:B)(x:Y)(hs:x∈(T j).source):
      x∈S.target ∧ S.symm x∈U j ∧ (A j) (S.symm x)∈e.source:=by
    exact ⟨hs.1.1,hs.1.2.2,hs.2⟩
  have exactIncl(j:B)(x:Y)(hs:x∈(T j).source):incl (S.symm x)=x:=
    (sv _).symm.trans (S.right_inv (input j x hs).1)
  have reads(j:B)(x:Y)(hs:x∈(T j).source):b x=(A j) (S.symm x):=by
    have z:=S.symm x
    exact ((congrArg b (exactIncl j x hs)).symm.trans (written _)).trans ((props j).2.2.2.2.1 (input j x hs).2.1)
  let readT(j:B):OriginalReferenceInverseRead α b e K lo hi:=by
    refine ⟨θ j,T j,?_,?_,?_,?_⟩
    · intro x xs
      have y:=angular j (S.symm x) ((props j).2.2.2.2.2.2.2 ((input j x xs).2.1))
      exact (exactIncl j x xs) ▸ And.intro y.2 y.1
    · intro w hw
      let C:=originalEndTrueAngularProductRoom α (θ j)
      have hw':w∈C.target ∧ C.symm w∈(T j).source:=hw
      let x:=C.symm w
      have xs:x∈(T j).source:=hw'.2
      have hx:incl (S.symm x)=x:=exactIncl j _ xs
      have zmem:= (props j).2.2.2.2.2.2.2 ((input j x xs).2.1)
      have target':D.b (S.symm x)∈e.source:=by
        have hb : D.b (S.symm x) = (A j) (S.symm x) := (props j).2.2.2.2.1 (input j x xs).2.1
        exact Eq.mpr (congrArg (fun t => t∈e.source) hb) (input j x xs).2.2
      have f:=smooth j (S.symm x) zmem target'
      have value:C (incl (S.symm x))=w:=(congrArg C hx).trans (C.right_inv hw'.1)
      have f':ContDiffAt ℝ ∞ ((e∘b)∘C.symm) w:=value ▸ f
      apply f'.contDiffWithinAt.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin] with w' hw''
        have xs':C.symm w'∈(T j).source:=hw''.2
        exact congrArg e (reads j _ xs').symm
      · exact congrArg e (reads j x xs).symm
    · intro y ky
      have yt:y∈e.target:=target ky
      have w:e.symm y∈W:=inside ⟨y,ky,rfl⟩
      have atar:e.symm y∈(A j).target:=(props j).2.2.2.2.2.1 w
      have au:(A j).symm (e.symm y)∈U j:=(props j).2.2.2.2.2.2.1 w
      exact ⟨yt,⟨atar,au⟩,sx ((A j).symm (e.symm y))⟩
    · intro x xs
      have e':b x=(A j) (S.symm x):=reads j _ xs
      exact ⟨e'.symm ▸ (input j x xs).2.2,(congrArg e e').symm⟩
  refine ⟨fun k=>readT (toOld k),?_,fun _=>rfl,?_⟩
  · intro j k dif
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (disj (toOld.injective.ne dif)) (input _ _ hx).2.1 (input _ _ hy).2.1
  · intro x small xK
    obtain ⟨y,hy,ey⟩:=xK
    have ew:D.b x∈W:=inside ⟨y,hy,ey⟩
    obtain ⟨j,hj⟩:=cover x small ew
    refine ⟨toOld.symm j,?_⟩
    change incl x∈(T (toOld (toOld.symm j))).source
    rw [toOld.apply_symm_apply]
    rw [←sv x]
    have left:S.symm (S x)=x:=S.left_inv (sx x)
    have nat:D.b x=(A j) x:=(props j).2.2.2.2.1 hj
    have es:D.b x∈e.source:=ey ▸ e.map_target (target hy)
    have hU:S.symm (S x)∈U j := Eq.mpr (congrArg (fun v=>v∈U j) left) hj
    have hA:S.symm (S x)∈(A j).source := (props j).2.2.1 hU
    have matchA:(A j) (S.symm (S x))=D.b x := (congrArg (A j) left).trans nat.symm
    have he:(A j) (S.symm (S x))∈e.source := Eq.mpr (congrArg (fun p=>p∈e.source) matchA) es
    exact ⟨⟨S.map_source (sx x),⟨hA,hU⟩⟩,he⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_common_physical_signed_test_reads_every_frozen_inverse_branch_in_its_own_genuine_angular_chart_with_actual_disjoint_support
