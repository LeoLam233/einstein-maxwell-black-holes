import C30RTod5TheSameLatePhysicalEndClockPacketsGiveOneRealCompactTruncationBookAndItsMatchedOriginalStationaryProductR3

namespace EMClassification.Tod4
open Set Filter Function Topology
open Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Ω" => (ℝ×ℝ)
local notation "P₃" => (ModelWithCorners.prod RModel 𝓘(ℝ,Ω))

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}

/-- Tightening the remembered physical cutoff is purely a restriction.
The actual time, angular chart and native frame are unchanged. -/
def c30rTod5_restrictTheSamePhysicalRimClock
    (adm:RestActualOriginalPhysicalEndReceipt H τ)
    {U V:Set (OrbitSpace H.flow H.outside)}{d:OrbitSpace H.flow H.outside→ℝ}
    (K:C30RTod5ActualDeepEndClock adm U d)(sub:V⊆U):C30RTod5ActualDeepEndClock adm V d :=
  let inc : c30rTod5ActualPhysicalSaturation adm V⊆c30rTod5ActualPhysicalSaturation adm U :=
    fun _ h=>by obtain ⟨p,hp,rfl⟩:=h;exact ⟨p,sub hp,rfl⟩
  { t:=K.t,ell:=K.ell,tS:=K.tS.mono inc,ellS:=K.ellS.mono inc,
    readEll:=fun p h=>K.readEll p (sub h),affine:=fun p h=>K.affine p (sub h),
    future:=fun p h=>K.future p (inc h),c:=K.c,k:=K.k,cp:=K.cp,kp:=K.kp,
    frame:=fun p h=>K.frame p (inc h) }

/-- The true cofinal relation can depend on the label, on the physical
radius convention, and on a corotating change. It is not required to
be an affine depth change. At the chosen late cut all source points
are read by the exact same prescribed inner clock. -/
theorem c30rTod5_an_actual_inner_clock_and_its_cofinal_physical_smooth_product_make_one_late_packet_on_the_same_label
    (adm:RestActualOriginalPhysicalEndReceipt H τ)
    {I Y:Type*}[TopologicalSpace Y][ch:ChartedSpace Ω Y][IsManifold 𝓘(ℝ,Ω) ∞ Y]
    (C:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) I)(i:I)
    (e k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×Y))
    (source:(C.room i:Set (OrbitSpace H.flow H.outside))=e.source)
    (depth:C.depth i=fun q=>(e q).1)(sub:k.source⊆e.source)
    (l a:ℝ)(target:k.target=Ioi l×ˢ(univ:Set Y))
    (clock:C30RTod5ActualDeepEndClock adm {q|q∈k.source ∧ a<(k q).1} (fun q=>(k q).1))
    (smooth:letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
        ContMDiffOn CutModel P₃ ∞ k k.source ∧ ContMDiffOn P₃ CutModel ∞ k.symm k.target)
    (closed:∀s>l,IsClosed (k.symm '' (Ici s×ˢ(univ:Set Y))))
    (cofinal:∀s>l,∃ b:ℝ,e.symm '' (Ioi b×ˢ(univ:Set Y))⊆k.symm '' (Ioi s×ˢ(univ:Set Y))) :
    ∃ P:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y) C i,
      P.charted=ch ∧ P.chart=k ∧ P.low=l ∧ a≤P.cut ∧ P.time.t=clock.t :=by
  let cut:=max (l+1) a
  have d:l<cut:=(lt_add_one l).trans_le (le_max_left _ _)
  have ac:a≤cut:=le_max_right _ _
  have h:∃b,C.start i≤b ∧ (C.above i b : Set (OrbitSpace H.flow H.outside))⊆
      k.symm '' (Ioi cut×ˢ(univ:Set Y)):=by
    obtain ⟨b,Hb⟩:=cofinal cut d
    refine ⟨max (C.start i) b,le_max_left _ _,?_⟩
    intro q hq
    change q∈(C.room i : Set (OrbitSpace H.flow H.outside)) ∧ max (C.start i) b<C.depth i q at hq
    apply Hb
    have inside:q∈e.source:=source ▸ hq.1
    exact ⟨e q,⟨(le_max_right _ _).trans_lt (congrFun depth q ▸ hq.2),mem_univ _⟩,e.left_inv inside⟩
  let P:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y) C i:=
    {charted:=ch,manifold:=inferInstance,chart:=k,low:=l,cut:=cut,deep:=d,
     source:=source.symm ▸ sub,target:=target,closed:=fun s S=>closed s (d.trans_le S),
     cofinal:=h,smooth:=smooth,
     time:=c30rTod5_restrictTheSamePhysicalRimClock adm clock
       (fun _ h=>⟨h.1,ac.trans_lt h.2⟩)}
  exact ⟨P,rfl,rfl,rfl,ac,rfl⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_an_actual_inner_clock_and_its_cofinal_physical_smooth_product_make_one_late_packet_on_the_same_label
