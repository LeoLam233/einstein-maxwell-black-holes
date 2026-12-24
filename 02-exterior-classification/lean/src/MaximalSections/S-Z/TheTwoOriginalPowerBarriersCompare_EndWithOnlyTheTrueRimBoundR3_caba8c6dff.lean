import C30RTod5TheActualSolvedOldGraphAndItsTwoGenuinePressureBarriersProduceOneContactRoomInAnyOfItsOwnADMChartsR3
import C30RTod5BothActualRoundedEndPowerProfilesKeepTheTrueReferenceHeightAndTheUniformPhysicalRadiusBoundR2

namespace EMClassification.Tod4
open Set Filter Function Topology
open Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform Tod3.ChartCovariance
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

variable {Q I:Type*}[TopologicalSpace Q]{Y:I→Type*}[∀i,TopologicalSpace (Y i)]

/-- A single phase-compatible signed model joins the strict power
barriers on both sides of the actual artificial seam. The actual
physical local signs alone are needed in the old graph comparison:
the zero residual, Hessian/symbol of the three graphs, frontier
and uniform shape at the true reference sphere are all obtained
from the same physical data. -/
theorem c30rTod5_the_real_original_solved_graph_is_trapped_on_its_whole_actual_joined_end_by_the_one_chosen_even_power_profile
    (B:ActualGraphNativeLogClockCollars Q I)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (er:∀i,(B.room i:Set Q)=(e i).source)
    (de:∀i,B.depth i=fun q=>(e i q).1)
    (sep:Pairwise (Disjoint on (fun i=>(e i).source)))
    (c:I→ℝ)(φ:I→ℝ→ℝ)(X:C30RTod5SamePhysicalCutRadius e c φ)
    (i:I)(b:ℝ)(early:B.start i≤b)(bc:b<c i)
    (ℓ:ℝ)(lp:0<ℓ)(read:∀s,φ i s=ℓ*(Real.exp (-s)-Real.exp (-c i)))
    (h:ℝ→ℝ)(R M:ℝ)(Rr:Real.exp (-b)<R)
    (hs:ContDiffOn ℝ ∞ h (Ioo (-R) R))
    (he:∀r∈Ioo (-R) R,h (-r)=h r)
    (endVal:h (Real.exp (-b)-Real.exp (-c i))=M)
    (bound:ℝ→ℝ)(hBound:∀r∈Icc (Real.exp (-c i)) (Real.exp (-b)),h (r-Real.exp (-c i))≤bound r):
    let K:=c30rTod5SameOriginalCut e c
    let d:K→ℝ:=X.radius∘Subtype.val
    let D:=ActualFillingDouble d
    let q:D→Q:=fun x=>x.val.2.val
    let C:Set D:={x|q x∈(e i).source ∧ b≤(e i (q x)).1}
    let r:D→ℝ:=fun x=>Real.exp (-(e i (q x)).1)
    let U:D→ℝ:=fun x=>h (r x-Real.exp (-c i))
    ∀(A:ActualSpatialMetricAtlas D)(W:ActualFillingNativeADMAtlas A)(s:ℝ)(u:D→ℝ),
    ContinuousOn u C→
    (∀p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)→
    W.pressureAdmissible s u→actualFillingCompactADMPhysicalResidual A W s u=0→
    (∀x∈C,(e i (q x)).1=b→|u x|≤M)→
    (∀x∈interior C,∃ p,x∈(A.chart p).source ∧
      let y:=(A.chart p) x
      let z:=actualFillingNativeADMRead p y
      let G:=W.metricAt s p
      let δ:SpaceTimeModel→L[ℝ]SpaceModel:=
        (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
      let sgnSlope(a:ℝ):GraphSlopeField:=fun w j=>
        fderiv ℝ ((fun v:D=>a*U v)∘(A.chart p).symm) (δ w) (endUnitAxis j)
      (∃O:Set SpaceModel,IsOpen O ∧ y∈O ∧ ContDiffOn ℝ 2 (U∘(A.chart p).symm) O) ∧
      (∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀v w,actualFillingPair4 (G z) v w=graphMinkowskiPair (L v) (L w)) ∧
      0<stationaryGraphPressure G (sgnSlope (-1)) z ∧
      0<stationaryGraphPressure G (sgnSlope 1) z ∧
      0<chartVectorDivergence G (stationaryGraphNormalCoord G (sgnSlope (-1))) z ∧
      chartVectorDivergence G (stationaryGraphNormalCoord G (sgnSlope 1)) z<0)→
    ∀x∈C,|u x|≤U x ∧ |u x|≤bound (r x):=by
  intro K d D q C r U A W s u uC uS P Z rim geom
  let a:D→ℝ:=fun x=> -U x
  obtain ⟨cc,uB,price,val,_⟩:=
    c30rTod5_the_same_original_end_height_is_one_even_physical_function_on_its_actual_entire_two_page_comparison_slab
      B e er de sep c φ X i b early bc ℓ lp read h R Rr hs he
  have bC:ContinuousOn a C:=uB.neg
  obtain ⟨_,_,_,fr⟩:=
    c30rTod5_the_true_signed_comparison_slab_ends_only_on_its_own_original_reference_depth_never_on_its_join
      B e er de sep c φ X i b early bc
  have sameRim:∀x∈C,x∈frontier C→a x≤u x ∧ u x≤U x:=by
    intro x hx Bx
    have f:=fr x hx Bx
    have E:U x=M:=(val x hx Bx).1.trans endVal
    change -U x≤u x ∧ u x≤U x
    rw [E]
    exact abs_le.mp (rim x hx f.1)
  have localRoom:∀x∈interior C,Nonempty (C30RTod5OnePhysicalTwoBarrierRoom u a U x):=by
    intro x hx
    obtain ⟨p,src,lc,LR,low,up,plus,minus⟩:=geom x hx
    have lowS:∃O:Set SpaceModel,IsOpen O ∧ (A.chart p) x∈O ∧
      ContDiffOn ℝ 2 (a∘(A.chart p).symm) O:=by
      obtain ⟨O,Oo,Xo,H⟩:=lc
      exact ⟨O,Oo,Xo,H.neg⟩
    have eu:(fun x:D=>(1:ℝ)*U x)=U:=funext (fun y=>one_mul _)
    have el:(fun x:D=>(-1:ℝ)*U x)=a:=funext (fun y=>neg_one_mul _)
    dsimp only at up minus low plus
    rw [eu] at up minus
    rw [el] at low plus
    exact c30rTod5_the_actual_solved_old_graph_requires_only_the_two_original_open_barrier_germs_and_comparison_signs
      A W s u a U uS P Z p x src lowS lc LR low up plus minus
  have compare:=c30rTod5_the_entire_same_filled_end_height_is_between_its_true_physical_barriers_without_a_seam_boundary
     C cc u a U uC bC uB sameRim localRoom
  intro x hx
  have b:|u x|≤U x:=abs_le.mpr (compare x hx)
  exact ⟨b,b.trans (hBound (r x) (price x hx))⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_real_original_solved_graph_is_trapped_on_its_whole_actual_joined_end_by_the_one_chosen_even_power_profile
