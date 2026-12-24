import C30RTod5TheSameActualLatePhysicalCutConsumesItsChosenFiniteCausalTestsAndProducesItsOwnOriginalMaximalSeedR2
import C30RTod5TheSameActuallyNormalizedSharpZerosPayAllCofinalADMInputsWithoutChangingPhysicalShift

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {M S I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [Fintype I]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {Y J:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Q" => (C30RBase H)
local notation "Ω" => (ℝ×ℝ)
local notation "AW" => (Σ i,J i)

/-- This registers the solved height on its actual positive copy
without switching to another ADM atlas, replacing its maximal PDE, or
selecting another original reference orbit. It is the registration
needed by the cofinal old-graph extraction. -/
theorem c30rTod5_the_original_maximal_height_of_one_actual_filled_double_uses_each_same_native_unchanged_chart_of_its_own_positive_copy
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(c:I→ℝ)(φ:I→ℝ→ℝ)
    (X:C30RTod5SamePhysicalCutRadius e c φ):
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    ∀(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (A:ActualFillingOriginalInteriorAndTerminalCharts
        (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q AW Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L I){S₀:Set ℝ}
      (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₀)
      (old:Bool×Q)(terminal:AW)
      (side:∀i,R.side i=Subtype.val ⁻¹' (e i).source)
      (U:Set Q)(Ucut:U⊆c30rTod5SameOriginalCut e c)
      (keep:∀q (Qq:q∈U),(⟨q,Ucut Qq⟩:c30rTod5SameOriginalCut e c)∉R.baseClosed)
      (ref:U),
    let K:=c30rTod5SameOriginalCut e c
    let d:K→ℝ:=X.radius∘Subtype.val
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    let _ : ChartedSpace SpaceModel D:=C.sameChartedSpace d
    let Z:=W.actualWholePhysicalFill old terminal
    (∀(q:K),q∉R.baseClosed→∀b p,q.val∈(extChartAt CutModel p).source→
      let x:=actualFillingDoubleIncl d b q
      let i:C30RTod5SignedFillIndex H AW:=.inl (b,p)
      x∈(C.chart i).source ∧ C.chart i x=(extChartAt CutModel p) q.val ∧
      ∀s:ℝ,Z.actualTensor 1 i (C.chart i x)=
        c30rGSharpFromOriginal N Qe p 1 (actualAxisRepack.symm (s,(extChartAt CutModel p) q.val))) →
    ∀(j:D→C30RTod5SignedFillIndex H AW)(Jo:∀x,x∈(C.chart (j x)).source),
      let A':=((Z.originalReferenceBookWithin W.one).asPrescribedStationaryCoordinateBook j Jo).ownSpatialAtlas
      ∀(F:C30RTod5ActualSameFillingSharpFamily A')(u:D→ᵇℝ),
      (∀ x,A'.chart x=C.chart (j x)) →
      (∀ q b,0<d q→j (actualFillingDoubleIncl d b q)=.inl (b,q.val)) →
      (∀ x y,F.G 1 x y=Z.actualTensor 1 (j x) y) →
      C30RTod5ActualNormalizedSharpZero F (actualFillingDoubleIncl d true ⟨ref.val,Ucut ref.property⟩) 1 u →
      (∀ p,ContDiffOn ℝ ∞ (u∘(A'.chart p).symm) (A'.chart p).target) ∧
      (F.nativeSharp 1).pressureAdmissible 1 u ∧
      actualFillingCompactADMPhysicalResidual A' (F.nativeSharp 1) 1 u=0 ∧
      ∀(p q:U),q.val∈(extChartAt CutModel p.val).source→
        let V:=actualFillingDoubleIncl d true ⟨p.val,Ucut p.property⟩
        let W:=actualFillingDoubleIncl d true ⟨q.val,Ucut q.property⟩
        let y:=(extChartAt CutModel p.val) q.val
        W∈(A'.chart V).source ∧ A'.chart V W=y ∧
        ∀ a:ℝ,F.G 1 V y=c30rGSharpFromOriginal N Qe p.val 1 (actualAxisRepack.symm (a,y)):=by
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  intro L A R S₀ W old terminal side U Ucut keep ref K d D C cs Z raw j Jo A' F u charts orig slot sol
  letI:ChartedSpace SpaceModel D:=cs
  letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
  have inverses (p:D):ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart p).symm (A'.chart p).target:=by
    have m:(A'.chart p)∈IsManifold.maximalAtlas CutModel ∞ D:=by
      rw [charts p];exact IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨j p,rfl⟩
    exact contMDiffOn_symm_of_mem_maximalAtlas m
  obtain ⟨_,smooth,eqn⟩:=F.the_same_normalized_sharp_zero_pays_every_native_room_input _ 1 u inverses sol
  refine ⟨smooth,(eqn 1).1,(eqn 1).2,?_⟩
  intro p q qroom V W' y
  have dx:0<d ⟨p.val,Ucut p.property⟩:=by
    refine lt_of_le_of_ne (A.dnonneg _) ?_
    intro hp
    obtain ⟨i,src⟩:=R.allJoins ⟨p.val,Ucut p.property⟩ hp.symm
    apply keep p.val p.property
    refine mem_iUnion.mpr ⟨i,src,?_⟩
    change d ⟨p.val,Ucut p.property⟩≤R.hi i
    rw [hp.symm]
    exact (R.loPositive i).le.trans (R.loLtHi i).le
  have Jv:j V=.inl (true,p.val):=orig _ true dx
  obtain ⟨qs,qread,qt⟩:=raw ⟨q.val,Ucut q.property⟩ (keep q.val q.property) true p.val qroom
  have eq:A'.chart V=C.chart (.inl (true,p.val)):=by rw [charts V,Jv]
  refine ⟨eq.symm ▸ qs,?_ ,?_⟩
  · rw [eq];exact qread
  · intro a
    rw [slot,Jv]
    simpa only [y,qread] using qt a

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_maximal_height_of_one_actual_filled_double_uses_each_same_native_unchanged_chart_of_its_own_positive_copy
